import Automata

/-
  Controls: each hypothesis or design choice in Automata.lean is needed.
  Each control shows that dropping it gives a concrete wrong answer.
-/

namespace Automata.Controls
open Automata

/-- A two-state toggle that outputs its state. -/
def toggle : Moore Unit Bool where
  σ := Bool
  init := false
  step := fun s _ => !s
  out := id

/-- A one-state machine that always outputs false. -/
def stuck : Moore Unit Bool where
  σ := Unit
  init := ()
  step := fun _ _ => ()
  out := fun _ => false

/-- C1: a map that respects init and steps but not outputs does not preserve
    behaviour, so `Hom.out` is needed (merging states by successors alone is wrong). -/
theorem c1_quotient_needs_output :
    (∀ s a, (fun (_ : toggle.σ) => ()) (toggle.step s a) = stuck.step () a) ∧
    beh toggle [()] ≠ beh stuck [()] := by
  refine ⟨fun _ _ => rfl, ?_⟩
  decide

/-- A product that advances the right component with the wrong input (always the
    first symbol it ever saw is replaced by a fixed one) breaks soundness. -/
def badProd (A B : Moore Bool Bool) : Moore Bool Bool where
  σ := A.σ × B.σ
  init := (A.init, B.init)
  step := fun s a => (A.step s.1 a, B.step s.2 true)
  out := fun s => A.out s.1 && B.out s.2

def bitIs (b : Bool) : Moore Bool Bool where
  σ := Bool
  init := false
  step := fun _ a => a == b
  out := id

/-- C2: the product must feed the same symbol to both sides. -/
theorem c2_product_same_symbol :
    beh (badProd (bitIs false) (bitIs false)) [false] ≠
      (beh (bitIs false) [false] && beh (bitIs false) [false]) := by
  decide

/-- C3: a memo whose key omits an input the value depends on answers stale:
    a store built for `f` gives a value that is not `g k`. -/
theorem c3_key_must_capture_inputs :
    lookup (build (fun (k : Nat) => k) [] [3]) 3 = some 3 ∧
    lookup (build (fun (k : Nat) => k) [] [3]) 3 ≠ some ((fun (k : Nat) => k + 1) 3) := by
  decide

/-- An insert that rebuilds the store from the new key alone (forgets the past). -/
def insertForget (f : Nat → Nat) (_ : List (Nat × Nat)) (k : Nat) : List (Nat × Nat) := [(k, f k)]

/-- C4: append-only matters: forgetting loses a key that was reached. -/
theorem c4_forgetting_loses_reach :
    1 ∈ keys (insertMemo (fun k => k) [(1, 1)] 2) ∧
    1 ∉ keys (insertForget (fun k => k) [(1, 1)] 2) := by
  decide

/-- C5: a hash-cons key must include the variable: two muxes with the same
    children but different variables mean different functions. -/
theorem c5_key_needs_variable :
    ev [Node.leaf false, Node.leaf true, Node.mux 0 0 1] (fun j => j == 0) 2 ≠
      ev [Node.leaf false, Node.leaf true, Node.mux 1 0 1] (fun j => j == 0) 2 := by
  simp [ev]

/-- C6: Shannon synthesis is exact only for tables that read variables below `n`:
    with `n = 0` a table reading variable 0 is synthesized wrong. -/
theorem c6_synthesis_needs_below :
    ev (synth 0 (fun x => x 0) []).1 (fun _ => true) (synth 0 (fun x => x 0) []).2 ≠
      (fun (x : Nat → Bool) => x 0) (fun _ => true) := by
  simp [synth, mkLeaf, mk, find, ev]

/-- C7: the product residual depends on both residual nodes: same left state,
    different right states give different product residuals. -/
theorem c7_product_memo_needs_both :
    resid (prod (· && ·) (bitIs true) (bitIs true)) (true, true) [] ≠
      resid (prod (· && ·) (bitIs true) (bitIs true)) (true, false) [] := by
  decide

end Automata.Controls

/-! Axiom report for every theorem in Automata.lean and this file. -/
#print axioms Automata.runFrom_append
#print axioms Automata.prod_runFrom
#print axioms Automata.prod_beh
#print axioms Automata.prod_comm
#print axioms Automata.prod_assoc
#print axioms Automata.cascade_runFrom
#print axioms Automata.cascade_beh
#print axioms Automata.hom_runFrom
#print axioms Automata.hom_beh
#print axioms Automata.toCanon_beh
#print axioms Automata.resid_eq_iff
#print axioms Automata.resid_step
#print axioms Automata.prod_resid
#print axioms Automata.prod_resid_congr
#print axioms Automata.insert_sound
#print axioms Automata.build_sound
#print axioms Automata.mem_keys_insert
#print axioms Automata.mem_keys_build
#print axioms Automata.keys_mono
#print axioms Automata.lookup_sound
#print axioms Automata.lookup_some
#print axioms Automata.incr_eq_scratch
#print axioms Automata.insert_nodup
#print axioms Automata.build_nodup
#print axioms Automata.ev_append
#print axioms Automata.find_spec
#print axioms Automata.find_lt
#print axioms Automata.mk_spec
#print axioms Automata.mk_wf
#print axioms Automata.mkLeaf_spec
#print axioms Automata.mkMux_spec
#print axioms Automata.cof_below
#print axioms Automata.synth_spec
#print axioms Automata.Controls.c1_quotient_needs_output
#print axioms Automata.Controls.c2_product_same_symbol
#print axioms Automata.Controls.c3_key_must_capture_inputs
#print axioms Automata.Controls.c4_forgetting_loses_reach
#print axioms Automata.Controls.c5_key_needs_variable
#print axioms Automata.Controls.c6_synthesis_needs_below
#print axioms Automata.Controls.c7_product_memo_needs_both
