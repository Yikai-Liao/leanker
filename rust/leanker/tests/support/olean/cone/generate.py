# SPDX-License-Identifier: BSD-2-Clause
"""Regenerate the authored Lean v2 compacted-region fixtures; not used by Cargo."""

from pathlib import Path
from struct import pack, pack_into


def words(*items):
    return pack("<" + "Q" * len(items), *items)


# Scalar word 1 stands for Name.anonymous, Level.zero, List.nil, or Nat zero.
ZERO = 1


class Part:
    def __init__(self, base):
        self.base = base
        self.data = bytearray(
            b"olean\x02\x01" + b"4.35.0".ljust(33, b"\0") + b"0" * 40 + words(base, 0)
        )

    def object(self, tag, payload, size=0, slots=0):
        self.data.extend(b"\0" * (-len(self.data) % 8))
        ptr = self.base + len(self.data)
        self.data.extend(pack("<IHBB", 0, size, slots, tag) + payload)
        return ptr

    def ctor(self, tag, *ptrs, data=b""):
        payload = words(*ptrs) + data
        return self.object(tag, payload, 8 + len(payload), len(ptrs))

    def array(self, *ptrs):
        return self.object(246, words(len(ptrs), len(ptrs), *ptrs))

    def name(self, text, prefix=ZERO):
        utf8 = text.encode("ascii")
        size = len(utf8) + 1
        string = self.object(249, words(size, size, len(utf8)) + utf8 + b"\0")
        return self.ctor(1, prefix, string, data=words(0))

    def num_name(self, value, prefix):
        return self.ctor(2, prefix, (value << 1) | 1, data=words(0))

    def imports(self, module, *, import_all=False):
        # Import { module, importAll, isExported, isMeta }
        return self.array(
            self.ctor(0, self.name(module), data=bytes([import_all, not import_all, 0]))
        )

    def identity(self, *, dependency=None):
        prop = self.ctor(3, ZERO, data=words(0))
        p = self.ctor(0, ZERO, data=words(0))
        outer = self.ctor(0, 3, data=words(0))
        p_to_p = self.ctor(7, ZERO, p, outer, data=bytes(9))
        signature = self.ctor(7, ZERO, prop, p_to_p, data=bytes(9))
        if dependency is not None:
            proof = self.ctor(4, self.name(dependency), ZERO, data=words(0))
        else:
            # fun (P : Prop) (p : P) => p
            inner = self.ctor(6, ZERO, p, p, data=bytes(9))
            proof = self.ctor(6, ZERO, prop, inner, data=bytes(9))
        return signature, proof

    def theorem(self, name, signature, proof):
        value = self.ctor(0, name, ZERO, signature)
        thm = self.ctor(0, value, proof, ZERO)
        return self.ctor(2, thm)

    def write(self, filename, empty, *, imports=None, constants=None):
        root = self.ctor(
            0, imports or empty, empty, constants or empty, empty, empty, data=b"\1"
        )
        pack_into("<Q", self.data, 88, root)
        self.data.extend(b"\0" * (-len(self.data) % 8))
        Path(__file__).with_name(filename).write_bytes(self.data)


def main():
    root = Part(0x10000000)
    root.write("ConeRoot.olean", root.array(), imports=root.imports("ConeMiddle"))

    middle = Part(0x20000000)
    signature, proof = middle.identity(dependency="HiddenId")
    public = middle.theorem(middle.name("PublicId"), signature, proof)
    middle.write(
        "ConeMiddle.olean",
        middle.array(),
        imports=middle.imports("ConeProvider", import_all=True),
        constants=middle.array(public),
    )

    provider = Part(0x30000000)
    empty = provider.array()
    provider.write("ConeProvider.olean", empty)

    server = Part(0x40000000)
    signature, proof = server.identity()
    server.write("ConeProvider.olean.server", empty)

    private = Part(0x50000000)
    hidden = private.theorem(private.name("HiddenId"), signature, proof)
    extra = private.theorem(private.name("ExtraId"), signature, proof)
    prefix = private.name("Numeric")
    numeric_only = private.theorem(private.num_name(42, prefix), signature, proof)
    numeric_sibling = private.theorem(private.num_name(43, prefix), signature, proof)
    string_sibling = private.theorem(private.name("43", prefix), signature, proof)
    private.write(
        "ConeProvider.olean.private",
        empty,
        constants=private.array(hidden, extra, numeric_only, numeric_sibling, string_sibling),
    )


if __name__ == "__main__":
    main()
