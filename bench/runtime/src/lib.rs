// SPDX-License-Identifier: BSD-2-Clause
#![forbid(unsafe_code)]

//! Compile pre-portability snapshots against the public runtime. The serial
//! benchmark must stay on the checker branch that never invokes these iterators.
pub use unipar::UnifiedRuntime;

/// Iterator syntax needed to type-check historical snapshots.
pub mod prelude {
    pub use unipar::prelude::*;

    /// Operations absent from the pinned public iterator interface.
    pub trait LegacyIterator: ParallelIterator {
        /// Accept the unit lower bound already satisfied by every chunk.
        fn with_min_len(self, minimum: usize) -> Self {
            assert_eq!(minimum, 1, "only unit grain is supported by this adapter");
            self
        }

        /// Fold fallible jobs on the runtime supplied by the older caller.
        fn try_for_each_on<E: Send>(
            self,
            rt: &unipar::UnifiedRuntime,
            check: impl Fn(Self::Item) -> Result<(), E> + Sync,
        ) -> Result<(), E> {
            let chunks = self.cost_hint();
            let step = |result: Result<(), E>, item| result.and_then(|()| check(item));
            if chunks < 2 {
                return self.fold_inline(Ok(()), &step, &|| false);
            }
            self.fold_chunks_parallel(rt, chunks, &|| Ok(()), &step, &|| false)
                .into_iter()
                .collect()
        }
    }

    impl<I: ParallelIterator> LegacyIterator for I {}
}
