# Verification inventory

All 1221 source modules were compiled on the reference host. See Verification/Result.log for the final declaration and axiom audit.

Build.tsv records the latest successful check for each source. Times are local UTC+8. The CumulativeJobPeakBytes column gives the cumulative process peak recorded for the respective serial job, so it is an upper bound for an individual file. Direct Lean runs used one worker, a 6000 MB default process limit (3348 MB for 76 smaller modules and 6400 MB for the final module) and the autoImplicit flag in Modules.tsv. Upstream modules were compiled from the pinned source directories, with only the matching Mathlib package cache and locally built modules on the search path. Replay.py uses the same module names and Lean options with a portable directory layout. Runtime and memory figures may vary.

Upstream.tsv lists unmodified Lean files only. Modified files contain provenance notices. The original statement was checked separately by Git blob, SHA-256 and literal prefix equality. Replay.py can repeat that comparison against the external official file. The public challenge placeholder is excluded.

The source archive and all file checksums are textual. No private environment paths, binary outputs or external project caches are needed. The direct compiler logs include final axiom reports at each completed milestone. When present, Reachable.tsv summarizes a local traversal of proof constants by defining module. The associated audit rejected unsafe declarations, missing constants and any axiom outside the allowed three. Lean's own axiom output can be reproduced with Replay.py.
