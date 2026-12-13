import Std.Sat.CNF.Basic
/-- Black box: the compiler does not inline it, so its argument is a run-time value; the kernel unfolds it. -/
@[noinline] def bb {α : Type u} (a : α) : α := a
