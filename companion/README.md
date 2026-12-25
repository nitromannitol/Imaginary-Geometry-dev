# Companion files: two statements proved with mating of trees

The files in `MoT/` and `MoTWeld/` come from the
[mating of trees repository of the leobon12 group](https://github.com/leobon12/mating-of-trees-lean), at its commit
25b405ec92ab. That group wrote them and allowed their publication here under the Apache License, Version 2.0 (file
`LICENSE` of this repository). They are copied byte for byte, and they are the files which `MoTWeld/Nodes76.lean`
imports, with that file; nothing else of that repository is here. Comments in them may mention files and scripts of
that repository which are not copied.

They prove two statements of Imaginary Geometry which this library states:

- `MoT.Weld.n76_2` (equal lengths at repeated visits), the statement of `IGBlueprint.n76_2`;
- `MoT.Weld.n76_3` (cutting a thin cone), the statement of `IGBlueprint.n76_3`.

Both are in `MoTWeld/Nodes76.lean`. `lake build` compiles them with the rest. This folder is on by default; a repository
which has its own copy of these files turns it off where it requires this library, with
``require ig_blueprint from git "..." @ "..." with Lean.NameMap.insert {} `companion "off"``.
