/-
  TDLean.Core.SetTac -- **`iset`: Mathlib's `set` tactic, without Mathlib.**

  `iset x : T := e with h` introduces the local definition `x : T := e`, replaces `e` by `x`
  in the goal and in every hypothesis (`rewrite … at *`, where it applies), and adds
  `h : x = e`; the type ascription and the `with` clause are optional. This is what Mathlib's
  `set` does (`Mathlib/Tactic/Set.lean`), with the same core steps (`let`, `rewrite`, `have`);
  modules of the core layer use it in place of `set`. The `← h` form is not provided.
-/

namespace TDLean.Core

/-- `iset x : T := e with h`: Mathlib's `set`, from core tactics only. -/
syntax (name := isetTac) "iset " ident (" : " term)? " := " term (" with " ident)? : tactic

macro_rules
  | `(tactic| iset $a:ident : $ty:term := $val:term with $h:ident) =>
    `(tactic| (let $a : $ty := $val
               try rewrite [show ($val : $ty) = $a from rfl] at *
               have $h : $a = ($val : $ty) := rfl))
  | `(tactic| iset $a:ident : $ty:term := $val:term) =>
    `(tactic| (let $a : $ty := $val
               try rewrite [show ($val : $ty) = $a from rfl] at *))
  | `(tactic| iset $a:ident := $val:term with $h:ident) =>
    `(tactic| (let $a := $val
               try rewrite [show $val = $a from rfl] at *
               have $h : $a = $val := rfl))
  | `(tactic| iset $a:ident := $val:term) =>
    `(tactic| (let $a := $val
               try rewrite [show $val = $a from rfl] at *))

end TDLean.Core
