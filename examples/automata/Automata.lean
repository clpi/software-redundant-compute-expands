/-
  Automata and circuits as faces of one append-only store.

  Part A: Moore machines. Product and cascade composition are sound,
  product is order independent up to behaviour, homomorphisms (quotients)
  preserve behaviour, and every machine maps into the one residual machine
  `Canon`, so hash-consing states by residual merges exactly the states
  that no word can tell apart. The product of two residual nodes is a
  function of the two nodes, so a memo keyed by them is sound.

  Part B: an append-only memo store. Incremental insertion in any order
  gives the same lookups as building from scratch, every stored value is
  the function of its key, keys never disappear, and each key is computed
  once.

  Part C: a hash-consed store of decision (mux) nodes. Appending never
  changes the meaning of an existing node, the hash-consing constructor
  is sound, and Shannon synthesis from a finite truth table returns a node
  whose evaluation equals the table on every input.
-/

namespace Automata

/-! ## Part A: Moore machines -/

structure Moore (α β : Type) where
  σ : Type
  init : σ
  step : σ → α → σ
  out : σ → β

variable {α β γ δ : Type}

def runFrom (M : Moore α β) : M.σ → List α → M.σ
  | s, [] => s
  | s, a :: w => runFrom M (M.step s a) w

def beh (M : Moore α β) (w : List α) : β := M.out (runFrom M M.init w)

theorem runFrom_append (M : Moore α β) (s : M.σ) (u v : List α) :
    runFrom M s (u ++ v) = runFrom M (runFrom M s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih (M.step s a)

/-- Synchronous product: both machines read the same symbol; outputs combined by `op`. -/
def prod (op : β → γ → δ) (A : Moore α β) (B : Moore α γ) : Moore α δ where
  σ := A.σ × B.σ
  init := (A.init, B.init)
  step := fun s a => (A.step s.1 a, B.step s.2 a)
  out := fun s => op (A.out s.1) (B.out s.2)

theorem prod_runFrom (op : β → γ → δ) (A : Moore α β) (B : Moore α γ)
    (s : A.σ) (t : B.σ) (w : List α) :
    runFrom (prod op A B) (s, t) w = (runFrom A s w, runFrom B t w) := by
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih => exact ih (A.step s a) (B.step t a)

theorem prod_beh (op : β → γ → δ) (A : Moore α β) (B : Moore α γ) (w : List α) :
    beh (prod op A B) w = op (beh A w) (beh B w) := by
  unfold beh
  show (prod op A B).out (runFrom (prod op A B) (A.init, B.init) w) = _
  rw [prod_runFrom]; rfl

/-- Order independence (swap): composing B with A gives the same behaviour. -/
theorem prod_comm (op : β → γ → δ) (A : Moore α β) (B : Moore α γ) (w : List α) :
    beh (prod op A B) w = beh (prod (fun y x => op x y) B A) w := by
  rw [prod_beh, prod_beh]

/-- Order independence (regrouping), for any outputs combinators that associate. -/
theorem prod_assoc {ε ζ η : Type} (op1 : β → γ → δ) (op2 : δ → ε → ζ)
    (op3 : γ → ε → η) (op4 : β → η → ζ)
    (h : ∀ x y z, op2 (op1 x y) z = op4 x (op3 y z))
    (A : Moore α β) (B : Moore α γ) (C : Moore α ε) (w : List α) :
    beh (prod op2 (prod op1 A B) C) w = beh (prod op4 A (prod op3 B C)) w := by
  rw [prod_beh, prod_beh, prod_beh, prod_beh, h]

/-- Output trace: the outputs after each consumed symbol. -/
def trace (M : Moore α β) : M.σ → List α → List β
  | _, [] => []
  | s, a :: w => M.out (M.step s a) :: trace M (M.step s a) w

/-- Cascade: B reads A's output after each step. -/
def cascade (A : Moore α β) (B : Moore β γ) : Moore α γ where
  σ := A.σ × B.σ
  init := (A.init, B.init)
  step := fun s a => (A.step s.1 a, B.step s.2 (A.out (A.step s.1 a)))
  out := fun s => B.out s.2

theorem cascade_runFrom (A : Moore α β) (B : Moore β γ) (s : A.σ) (t : B.σ)
    (w : List α) :
    runFrom (cascade A B) (s, t) w = (runFrom A s w, runFrom B t (trace A s w)) := by
  induction w generalizing s t with
  | nil => rfl
  | cons a w ih => exact ih (A.step s a) (B.step t (A.out (A.step s a)))

theorem cascade_beh (A : Moore α β) (B : Moore β γ) (w : List α) :
    beh (cascade A B) w = beh B (trace A A.init w) := by
  unfold beh
  show B.out (runFrom (cascade A B) (A.init, B.init) w).2 = _
  rw [cascade_runFrom]

/-- A homomorphism (a quotient map when surjective) between machines. -/
structure Hom (A B : Moore α β) where
  h : A.σ → B.σ
  init : h A.init = B.init
  step : ∀ s a, h (A.step s a) = B.step (h s) a
  out : ∀ s, B.out (h s) = A.out s

theorem hom_runFrom {A B : Moore α β} (f : Hom A B) (s : A.σ) (w : List α) :
    f.h (runFrom A s w) = runFrom B (f.h s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => rw [runFrom, ih, f.step]; rfl

theorem hom_beh {A B : Moore α β} (f : Hom A B) (w : List α) : beh A w = beh B w := by
  unfold beh; rw [← f.out, hom_runFrom, f.init]

/-- Residual of a state: what every remaining word makes it output. -/
def resid (M : Moore α β) (s : M.σ) : List α → β := fun w => M.out (runFrom M s w)

/-- The one residual machine, started at residual `r0`. All machines over
    `α`, `β` share its state type, so residual nodes are shared across machines. -/
def Canon (r0 : List α → β) : Moore α β where
  σ := List α → β
  init := r0
  step := fun r a => fun w => r (a :: w)
  out := fun r => r []

/-- Every machine maps into the residual machine. -/
def toCanon (M : Moore α β) : Hom M (Canon (resid M M.init)) where
  h := resid M
  init := rfl
  step := fun _ _ => rfl
  out := fun _ => rfl

theorem toCanon_beh (M : Moore α β) (w : List α) :
    beh M w = beh (Canon (resid M M.init)) w := hom_beh (toCanon M) w

/-- Hash-consing by residual is exact: two states (of any two machines) get
    the same residual node iff no word distinguishes them. -/
theorem resid_eq_iff (A B : Moore α β) (s : A.σ) (t : B.σ) :
    resid A s = resid B t ↔ ∀ w, A.out (runFrom A s w) = B.out (runFrom B t w) := by
  constructor
  · intro h w; exact congrFun h w
  · intro h; funext w; exact h w

/-- Residual of a successor is the shifted residual: the residual store's
    transition is a function of the node alone. -/
theorem resid_step (M : Moore α β) (s : M.σ) (a : α) :
    resid M (M.step s a) = (Canon (resid M s)).step (resid M s) a := rfl

/-- The product's residual at a pair is a function of the two residual nodes,
    so a product memo keyed by (node, node) is sound. -/
theorem prod_resid (op : β → γ → δ) (A : Moore α β) (B : Moore α γ) (s : A.σ) (t : B.σ) :
    resid (prod op A B) (s, t) = fun w => op (resid A s w) (resid B t w) := by
  funext w; unfold resid
  show (prod op A B).out (runFrom (prod op A B) (s, t) w) = _
  rw [prod_runFrom]; rfl

theorem prod_resid_congr (op : β → γ → δ) (A A' : Moore α β) (B B' : Moore α γ)
    (s : A.σ) (s' : A'.σ) (t : B.σ) (t' : B'.σ)
    (hs : resid A s = resid A' s') (ht : resid B t = resid B' t') :
    resid (prod op A B) (s, t) = resid (prod op A' B') (s', t') := by
  rw [prod_resid, prod_resid, hs, ht]

/-! ## Part B: an append-only memo store -/

section Memo
variable {K V : Type} [DecidableEq K]

def keys (S : List (K × V)) : List K := S.map Prod.fst

/-- Every stored value is the function of its key. -/
def Sound (f : K → V) (S : List (K × V)) : Prop := ∀ p ∈ S, p.2 = f p.1

def lookup : List (K × V) → K → Option V
  | [], _ => none
  | p :: S, k => if p.1 = k then some p.2 else lookup S k

/-- Insert computes `f k` only for a new key; an existing entry is never overwritten. -/
def insertMemo (f : K → V) (S : List (K × V)) (k : K) : List (K × V) :=
  if k ∈ keys S then S else S ++ [(k, f k)]

def build (f : K → V) (S : List (K × V)) (ks : List K) : List (K × V) :=
  ks.foldl (insertMemo f) S

theorem insert_sound (f : K → V) (S : List (K × V)) (k : K) (h : Sound f S) :
    Sound f (insertMemo f S k) := by
  unfold insertMemo; split
  · exact h
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact h p hp
    · simp at hp; subst hp; rfl

theorem build_sound (f : K → V) (ks : List K) : ∀ (S : List (K × V)),
    Sound f S → Sound f (build f S ks) := by
  induction ks with
  | nil => intro S h; exact h
  | cons k ks ih => intro S h; exact ih _ (insert_sound f S k h)

theorem mem_keys_insert (f : K → V) (S : List (K × V)) (k j : K) :
    j ∈ keys (insertMemo f S k) ↔ j ∈ keys S ∨ j = k := by
  unfold insertMemo; split
  · constructor
    · intro h; exact Or.inl h
    · rintro (h | h)
      · exact h
      · subst h; assumption
  · simp [keys]

/-- Keys after a build are exactly the old keys and the inserted ones. -/
theorem mem_keys_build (f : K → V) (ks : List K) : ∀ (S : List (K × V)) (j : K),
    j ∈ keys (build f S ks) ↔ j ∈ keys S ∨ j ∈ ks := by
  induction ks with
  | nil => intro S j; simp [build]
  | cons k ks ih =>
    intro S j
    show j ∈ keys (build f (insertMemo f S k) ks) ↔ _
    rw [ih, mem_keys_insert]
    simp only [List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- Monotone reach: a key once stored stays stored. -/
theorem keys_mono (f : K → V) (S : List (K × V)) (ks : List K) (j : K)
    (h : j ∈ keys S) : j ∈ keys (build f S ks) :=
  (mem_keys_build f ks S j).mpr (Or.inl h)

theorem lookup_sound (f : K → V) : ∀ (S : List (K × V)) (k : K) (v : V),
    Sound f S → lookup S k = some v → v = f k := by
  intro S; induction S with
  | nil => intro k v _ h; simp [lookup] at h
  | cons p S ih =>
    intro k v hs h
    unfold lookup at h; split at h
    · rename_i hk; simp at h; subst h; rw [← hk]; exact hs p List.mem_cons_self
    · exact ih k v (fun q hq => hs q (List.mem_cons_of_mem _ hq)) h

theorem lookup_some (S : List (K × V)) (k : K) (h : k ∈ keys S) :
    ∃ v, lookup S k = some v := by
  induction S with
  | nil => simp [keys] at h
  | cons p S ih =>
    unfold lookup; split
    · exact ⟨_, rfl⟩
    · rename_i hk
      apply ih
      simp only [keys, List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h.symm hk
      · exact h

/-- Incremental equals scratch: any two builds whose inserted keys have the
    same members answer every lookup identically (with `f k`, or nothing). -/
theorem incr_eq_scratch (f : K → V) (S₁ S₂ : List (K × V)) (ks₁ ks₂ : List K)
    (h₁ : Sound f S₁) (h₂ : Sound f S₂)
    (hk : ∀ j, (j ∈ keys S₁ ∨ j ∈ ks₁) ↔ (j ∈ keys S₂ ∨ j ∈ ks₂)) (k : K) :
    lookup (build f S₁ ks₁) k = lookup (build f S₂ ks₂) k := by
  have s₁ := build_sound f ks₁ S₁ h₁
  have s₂ := build_sound f ks₂ S₂ h₂
  by_cases hm : k ∈ keys (build f S₁ ks₁)
  · have hm₂ : k ∈ keys (build f S₂ ks₂) := by
      rw [mem_keys_build] at hm ⊢; exact (hk k).mp hm
    obtain ⟨v₁, e₁⟩ := lookup_some _ k hm
    obtain ⟨v₂, e₂⟩ := lookup_some _ k hm₂
    rw [e₁, e₂, lookup_sound f _ k v₁ s₁ e₁, lookup_sound f _ k v₂ s₂ e₂]
  · have hm₂ : k ∉ keys (build f S₂ ks₂) := by
      rw [mem_keys_build] at hm ⊢; exact fun h => hm ((hk k).mpr h)
    have none_of : ∀ (T : List (K × V)), k ∉ keys T → lookup T k = none := by
      intro T; induction T with
      | nil => intro _; rfl
      | cons p T ih =>
        intro hn; unfold lookup; split
        · rename_i e
          exact absurd (by simp only [keys, List.map_cons, List.mem_cons]; exact Or.inl e.symm) hn
        · exact ih (fun h => hn (by simp only [keys, List.map_cons, List.mem_cons]; exact Or.inr h))
    rw [none_of _ hm, none_of _ hm₂]

/-- Each key is computed once: a build from a store with distinct keys keeps them distinct. -/
theorem insert_nodup (f : K → V) (S : List (K × V)) (k : K) (h : (keys S).Nodup) :
    (keys (insertMemo f S k)).Nodup := by
  unfold insertMemo; split
  · exact h
  · rename_i hk
    simp only [keys, List.map_append, List.map_cons, List.map_nil]
    exact List.pairwise_append.mpr ⟨h, List.pairwise_singleton _ _, by
      intro a ha b hb; simp at hb; subst hb; intro e; subst e; exact hk ha⟩

theorem build_nodup (f : K → V) (ks : List K) : ∀ (S : List (K × V)),
    (keys S).Nodup → (keys (build f S ks)).Nodup := by
  induction ks with
  | nil => intro S h; exact h
  | cons k ks ih => intro S h; exact ih _ (insert_nodup f S k h)

end Memo

/-! ## Part C: a hash-consed store of decision (mux) nodes -/

inductive Node where
  | leaf (b : Bool)
  | mux (v lo hi : Nat)
  deriving DecidableEq

abbrev Store := List Node

/-- Meaning of node `i` under assignment `x`: `mux v lo hi` reads variable `v`.
    Children are followed only when their index is smaller, so evaluation is total. -/
def ev (S : Store) (x : Nat → Bool) (i : Nat) : Bool :=
  match S[i]? with
  | some (Node.leaf b) => b
  | some (Node.mux v lo hi) =>
      if x v then (if hi < i then ev S x hi else false)
      else (if lo < i then ev S x lo else false)
  | none => false
termination_by i

/-- Well formed: every mux points to strictly earlier nodes. -/
def WF (S : Store) : Prop := ∀ i v lo hi, S[i]? = some (Node.mux v lo hi) → lo < i ∧ hi < i

/-- Appending never changes the meaning of an existing node: no drift. -/
theorem ev_append (S T : Store) (x : Nat → Bool) (i : Nat) (hi : i < S.length) :
    ev (S ++ T) x i = ev S x i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hg : (S ++ T)[i]? = S[i]? := List.getElem?_append_left hi
    rw [ev, ev, hg]
    split
    · rfl
    · rename_i v lo hi' _
      by_cases hx : x v
      · simp only [hx, if_true]
        by_cases h : hi' < i
        · simp only [h, dif_pos, if_true]; exact ih hi' h (by omega)
        · simp [h]
      · simp only [hx]
        by_cases h : lo < i
        · simp only [h, if_true]; exact ih lo h (by omega)
        · simp [h]
    · rfl

def find (n : Node) : Store → Option Nat
  | [] => none
  | m :: S => if m = n then some 0 else (find n S).map (· + 1)

theorem find_spec (n : Node) : ∀ (S : Store) (i : Nat), find n S = some i → S[i]? = some n := by
  intro S; induction S with
  | nil => intro i h; simp [find] at h
  | cons m S ih =>
    intro i h; unfold find at h; split at h
    · rename_i e; simp at h; subst h; subst e; rfl
    · cases hf : find n S with
      | none => rw [hf] at h; simp at h
      | some j => rw [hf] at h; simp at h; subst h; exact ih j hf

theorem find_lt (n : Node) (S : Store) (i : Nat) (h : find n S = some i) : i < S.length := by
  have := find_spec n S i h
  exact (List.getElem?_eq_some_iff.mp this).1

/-- Hash-consing constructor: return the existing node or append it. -/
def mk (S : Store) (n : Node) : Store × Nat :=
  match find n S with
  | some i => (S, i)
  | none => (S ++ [n], S.length)

def mkLeaf (S : Store) (b : Bool) : Store × Nat := mk S (Node.leaf b)

/-- Reduced: equal children collapse; otherwise hash-cons the mux. -/
def mkMux (S : Store) (v lo hi : Nat) : Store × Nat :=
  if lo = hi then (S, lo) else mk S (Node.mux v lo hi)

/-- What `mk` returns: an extension of the store, and an index holding the node. -/
theorem mk_spec (S : Store) (n : Node) :
    (∃ T, (mk S n).1 = S ++ T) ∧ (mk S n).1[(mk S n).2]? = some n ∧
    (mk S n).2 < (mk S n).1.length ∧
    ((mk S n).2 < S.length ∨ (mk S n).2 = S.length) := by
  unfold mk; split
  · rename_i i h
    exact ⟨⟨[], by simp⟩, find_spec n S i h, find_lt n S i h, Or.inl (find_lt n S i h)⟩
  · refine ⟨⟨[n], rfl⟩, ?_, by simp, Or.inr rfl⟩
    simp

theorem mk_wf (S : Store) (n : Node) (wf : WF S)
    (hn : ∀ v lo hi, n = Node.mux v lo hi → lo < S.length ∧ hi < S.length) :
    WF (mk S n).1 := by
  unfold mk; split
  · exact wf
  · intro i v lo hi h
    by_cases hi' : i < S.length
    · rw [List.getElem?_append_left hi'] at h; exact wf i v lo hi h
    · have hle : S.length ≤ i := by omega
      rw [List.getElem?_append_right hle] at h
      cases hk : i - S.length with
      | zero =>
        rw [hk] at h; simp at h
        have := hn v lo hi h; omega
      | succ k => rw [hk] at h; simp at h

theorem mkLeaf_spec (S : Store) (b : Bool) (wf : WF S) (x : Nat → Bool) :
    WF (mkLeaf S b).1 ∧ (∃ T, (mkLeaf S b).1 = S ++ T) ∧
    (mkLeaf S b).2 < (mkLeaf S b).1.length ∧ ev (mkLeaf S b).1 x (mkLeaf S b).2 = b := by
  obtain ⟨hT, hg, hl, _⟩ := mk_spec S (Node.leaf b)
  refine ⟨mk_wf S _ wf (by intro v lo hi h; cases h), hT, hl, ?_⟩
  unfold mkLeaf; rw [ev, hg]

theorem mkMux_spec (S : Store) (v lo hi : Nat) (wf : WF S)
    (hl : lo < S.length) (hh : hi < S.length) (x : Nat → Bool) :
    WF (mkMux S v lo hi).1 ∧ (∃ T, (mkMux S v lo hi).1 = S ++ T) ∧
    (mkMux S v lo hi).2 < (mkMux S v lo hi).1.length ∧
    ev (mkMux S v lo hi).1 x (mkMux S v lo hi).2 = (if x v then ev S x hi else ev S x lo) := by
  unfold mkMux; split
  · rename_i e; subst e
    exact ⟨wf, ⟨[], by simp⟩, hl, by split <;> rfl⟩
  · obtain ⟨⟨T, hT⟩, hg, hlen, hpos⟩ := mk_spec S (Node.mux v lo hi)
    have wf' := mk_wf S (Node.mux v lo hi) wf (by intro v' lo' hi' h; injection h with h1 h2 h3; subst h2; subst h3; exact ⟨hl, hh⟩)
    refine ⟨wf', ⟨T, hT⟩, hlen, ?_⟩
    have hlt := wf' _ v lo hi hg
    rw [ev, hg]; simp only
    have e1 : ev (mk S (Node.mux v lo hi)).1 x hi = ev S x hi := by rw [hT]; exact ev_append S T x hi hh
    have e2 : ev (mk S (Node.mux v lo hi)).1 x lo = ev S x lo := by rw [hT]; exact ev_append S T x lo hl
    by_cases hx : x v
    · simp only [hx, if_true, hlt.2]; exact e1
    · simp only [hx, hlt.1, if_true]; exact e2

/-- `t` reads only variables below `n`. -/
def Below (t : (Nat → Bool) → Bool) (n : Nat) : Prop :=
  ∀ x y, (∀ j, j < n → x j = y j) → t x = t y

/-- Cofactor: fix variable `v` to `b`. -/
def cof (t : (Nat → Bool) → Bool) (v : Nat) (b : Bool) : (Nat → Bool) → Bool :=
  fun x => t (fun j => if j = v then b else x j)

/-- Shannon synthesis of a truth table into the shared store (top variable `n-1`). -/
def synth : Nat → ((Nat → Bool) → Bool) → Store → Store × Nat
  | 0, t, S => mkLeaf S (t (fun _ => false))
  | n + 1, t, S =>
    let p := synth n (cof t n false) S
    let q := synth n (cof t n true) p.1
    mkMux q.1 n p.2 q.2

theorem cof_below (t : (Nat → Bool) → Bool) (n : Nat) (b : Bool) (h : Below t (n + 1)) :
    Below (cof t n b) n := by
  intro x y hxy; unfold cof; apply h; intro j hj
  by_cases e : j = n
  · simp [e]
  · simp only [e, if_false]; exact hxy j (by omega)

/-- Circuitization is exact: the synthesized node evaluates to the table on
    every input, the store only grows, and stays well formed. -/
theorem synth_spec : ∀ (n : Nat) (t : (Nat → Bool) → Bool) (S : Store), WF S → Below t n →
    WF (synth n t S).1 ∧ (∃ T, (synth n t S).1 = S ++ T) ∧
    (synth n t S).2 < (synth n t S).1.length ∧ ∀ x, ev (synth n t S).1 x (synth n t S).2 = t x := by
  intro n; induction n with
  | zero =>
    intro t S wf hb
    obtain ⟨w, e, l, _⟩ := mkLeaf_spec S (t (fun _ => false)) wf (fun _ => false)
    refine ⟨w, e, l, fun x => ?_⟩
    obtain ⟨_, _, _, ev0⟩ := mkLeaf_spec S (t (fun _ => false)) wf x
    show ev (mkLeaf S _).1 x (mkLeaf S _).2 = t x
    rw [ev0]; exact hb _ _ (fun j hj => absurd hj (Nat.not_lt_zero j))
  | succ n ih =>
    intro t S wf hb
    obtain ⟨wp, ⟨Tp, ep⟩, lp, evp⟩ := ih (cof t n false) S wf (cof_below t n false hb)
    obtain ⟨wq, ⟨Tq, eq⟩, lq, evq⟩ := ih (cof t n true) (synth n (cof t n false) S).1 wp (cof_below t n true hb)
    have lp' : (synth n (cof t n false) S).2 < (synth n (cof t n true) (synth n (cof t n false) S).1).1.length := by
      rw [eq, List.length_append]; omega
    obtain ⟨wm, ⟨Tm, em⟩, lm, _⟩ := mkMux_spec _ n _ _ wq lp' lq (fun _ => false)
    refine ⟨wm, ⟨Tp ++ Tq ++ Tm, ?_⟩, lm, fun x => ?_⟩
    · show (mkMux _ _ _ _).1 = _
      rw [em, eq, ep]; simp
    · obtain ⟨_, _, _, evm⟩ := mkMux_spec _ n _ _ wq lp' lq x
      show ev (mkMux _ _ _ _).1 x (mkMux _ _ _ _).2 = t x
      rw [evm]
      have hpx : ev (synth n (cof t n true) (synth n (cof t n false) S).1).1 x (synth n (cof t n false) S).2
          = cof t n false x := by rw [eq, ev_append _ _ _ _ lp]; exact evp x
      have fix : ∀ b, x n = b → cof t n b x = t x := by
        intro b hb'; unfold cof; congr 1; funext j; by_cases e : j = n
        · subst e; simp [hb']
        · simp [e]
      by_cases hx : x n
      · simp only [hx, if_true]; rw [evq x]; exact fix true hx
      · simp only [hx]; rw [hpx]; exact fix false (by simpa using hx)

end Automata
