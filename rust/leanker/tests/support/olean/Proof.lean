-- SPDX-License-Identifier: BSD-2-Clause
prelude

def Gate : Prop := ∀ P : Prop, P → P

theorem PropId : ∀ P : Prop, P → P := fun _ h => h
