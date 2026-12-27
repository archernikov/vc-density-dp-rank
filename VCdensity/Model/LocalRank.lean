module

public import VCdensity.Model.Parameters
public import VCdensity.Subadditivity

/-! # Local rank and NIP over an arbitrary theory -/

namespace VC
@[expose] public section

/-! ## Local rank bounds

A bound on a pack is witnessed by a tuple containing it in a partial
type of bounded depth. This formulation keeps rank assumptions local
even when the ambient theory has IP. For a countable pack we require
finite rank on each of its finite parts.
-/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b d : Pack Ω}
    {m n k d r s : ℕ} {T₀ T₁ : L.Theory} {p : Set (L.Formula (Fin m))}
    {q : Set (L.Formula (Fin n))} {x : Fin m → Ω}

theorem Depth.weaken (h : Depth T₀ p d) (hT : T₁ ⊆ T₀) : Depth T₁ p d := by
  obtain ⟨l, ψ, h⟩ := h
  refine ⟨l, ψ, fun n => ?_⟩
  obtain ⟨N, b, hb⟩ := h n
  have : N ⊨ T₁ := Theory.Model.mono (inferInstance : N ⊨ T₀) hT
  exact ⟨Theory.ModelType.of _ N, b, hb⟩

theorem Realizes.same {N : Type} [L.Structure N] {y : Fin m → N}
    (hx : Realizes p x) (he : Same L x y) : Realizes p y :=
  fun φ hφ => (he φ).mp (hx φ hφ)

theorem Realizes.act (hx : Realizes p x) (f : Ω ≃[L] Ω) : Realizes p (f ∘ x) :=
  hx.same (Same.equiv f x)

theorem holds_act {φ : L.Formula (Fin m ⊕ Fin k)} {b : Fin k → Ω} (f : Ω ≃[L] Ω) :
    Holds φ (f ∘ x) (f ∘ b) ↔ Holds φ x b :=
  (Same.map_elim f.toElementaryEmbedding x b φ).symm

def tensor (p : Set (L.Formula (Fin m))) (q : Set (L.Formula (Fin n))) :
    Set (L.Formula (Fin (m+n))) :=
  (fun φ => Formula.relabel (Fin.castAdd n) φ) '' p ∪
  (fun φ => Formula.relabel (Fin.natAdd m) φ) '' q

theorem realizes_tensor {y : Fin n → Ω} :
    Realizes (tensor p q) (Fin.append x y) ↔ Realizes p x ∧ Realizes q y := by
  have h₁ : Fin.append x y ∘ Fin.castAdd n = x := funext (Fin.append_left x y)
  have h₂ : Fin.append x y ∘ Fin.natAdd m = y := funext (Fin.append_right x y)
  constructor
  · intro h
    constructor
    · intro φ hφ
      simpa only [Formula.realize_relabel, h₁] using h _ (.inl ⟨φ, hφ, rfl⟩)
    · intro φ hφ
      simpa only [Formula.realize_relabel, h₂] using h _ (.inr ⟨φ, hφ, rfl⟩)
  rintro ⟨hp, hq⟩ _ (⟨φ, hφ, rfl⟩|⟨φ, hφ, rfl⟩)
  · simpa only [Formula.realize_relabel, h₁] using hp φ hφ
  · simpa only [Formula.realize_relabel, h₂] using hq φ hφ

theorem tensor_bound (hp : ¬Depth T₀ p (r+1)) (hq : ¬Depth T₀ q (s+1)) :
    ¬Depth T₀ (tensor p q) (r+s+1) :=
  subadditivity (fun _ _ _ => realizes_tensor.mp) hp hq

def Low (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (d : ℕ) (a : Pack Ω) : Prop :=
  ∃ (m : ℕ) (x : Fin m → Ω) (p : Set (L.Formula (Fin m))),
    a ≤ Pack.of x ∧ Realizes p x ∧ ¬Depth (L.completeTheory Ω) p (d+1)

def Tame (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (a : Pack Ω) : Prop :=
  ∀ x ∈ a, ∃ d, Low L d (Pack.one x)

theorem Realizes.low [Ω ⊨ T₀] (hx : Realizes p x) (hp : ¬Depth T₀ p (r+1)) :
    Low L r (Pack.of x) :=
  ⟨m, x, p, le_rfl, hx, fun h => hp (h.weaken fun _ hφ => Theory.realize_sentence_of_mem T₀ hφ)⟩

namespace Low

theorem mono (h : Low L d a) (hb : b ≤ a) : Low L d b := by
  obtain ⟨m, x, p, hx, hp, hd⟩ := h
  exact ⟨m, x, p, hb.trans hx, hp, hd⟩

theorem up (h : Low L r a) (hr : r ≤ s) : Low L s a := by
  obtain ⟨m, x, p, hx, hp, hd⟩ := h
  exact ⟨m, x, p, hx, hp, fun e => hd (e.mono (Nat.succ_le_succ hr))⟩

theorem fin (h : Low L d a) : a.Fin := by
  obtain ⟨m, x, _, hx, _⟩ := h
  exact (Pack.fin_of x).mono hx

theorem act (h : Low L d a) (f : Ω ≃[L] Ω) : Low L d (f • a) := by
  obtain ⟨m, x, p, hx, hp, hd⟩ := h
  exact ⟨m, f ∘ x, p, by rw [← Pack.act_of]; exact Pack.act_le hx _, hp.act f, hd⟩

theorem sup (h : Low L r a) (h' : Low L s b) : Low L (r+s) (a ⊔ b) := by
  obtain ⟨m, x, p, hx, hp, hd⟩ := h
  obtain ⟨n, y, q, hy, hq, he⟩ := h'
  refine ⟨m+n, Fin.append x y, tensor p q, sup_le (hx.trans ?_) (hy.trans ?_),
    realizes_tensor.mpr ⟨hp, hq⟩, tensor_bound hd he⟩
  · exact Pack.of_le.mpr fun i => ⟨Fin.castAdd n i, Fin.append_left _ _ _⟩
  · exact Pack.of_le.mpr fun j => ⟨Fin.natAdd m j, Fin.append_right _ _ _⟩

theorem bot (L : Language.{0, 0}) (Ω : Type) [L.Structure Ω] : Low L 0 (⊥ : Pack Ω) := by
  refine ⟨0, Fin.elim0, ∅, bot_le, fun _ h => h.elim, ?_⟩
  rintro ⟨l, ψ, h⟩
  obtain ⟨N, b, hb⟩ := h 2
  obtain ⟨x, _, hx⟩ := hb (fun _ => 0)
  obtain ⟨y, _, hy⟩ := hb (fun _ => 1)
  rw [Subsingleton.elim y x] at hy
  exact (by decide : (1 : Fin 2) ≠ 0) ((hy 0 0).mp ((hx 0 0).mpr rfl))

theorem tame (h : Low L d a) : Tame L a := by
  intro x hx
  refine ⟨d, h.mono ?_⟩
  intro y hy
  exact (Pack.mem_one.mp hy).symm ▸ hx

end Low

namespace Tame

theorem mono (h : Tame L a) (hb : b ≤ a) : Tame L b := fun x hx => h x (hb hx)

theorem sup (h : Tame L a) (h' : Tame L b) : Tame L (a ⊔ b) :=
  fun x hx => (Pack.mem_sup.mp hx).elim (h x) (h' x)

theorem join [Countable ι] {p : ι → Pack Ω} (h : ∀ i, Tame L (p i)) :
    Tame L (Pack.join p) := by
  intro x hx
  obtain ⟨i, hi⟩ := Pack.mem_join.mp hx
  exact h i x hi

theorem act (h : Tame L a) (f : Ω ≃[L] Ω) : Tame L (f • a) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨d, hd⟩ := h x hx
  exact ⟨d, (hd.act f).mono fun y hy => ⟨x, rfl, (Pack.mem_one.mp hy).symm⟩⟩

theorem low (h : Tame L a) (ha : a.Fin) : ∃ d, Low L d a := by
  suffices ∀ s : Set Ω, s.Finite → s ⊆ (a : Set Ω) → ∃ (d : ℕ) (b : Pack Ω), Low L d b ∧ s ⊆ (b : Set Ω) by
    obtain ⟨d, b, hb, hba⟩ := this _ ha Set.Subset.rfl
    exact ⟨d, hb.mono hba⟩
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, ⊥, Low.bot _ _, Set.empty_subset _⟩
  | @insert x s hx hs ih =>
    intro he
    obtain ⟨d, b, hb, hba⟩ := ih ((Set.subset_insert _ _).trans he)
    obtain ⟨r, hr⟩ := h x (he (Set.mem_insert _ _))
    refine ⟨_, _, hr.sup hb, ?_⟩
    rintro y hy
    exact (Set.mem_insert_iff.mp hy).imp id (fun hz => hba hz)

end Tame

end

/-! ## Local NIP and tests with arbitrary variable sets

We use the orbit of the fixed point whenever we transport a test by
an automorphism. Its finite projections sit inside partial types for
which the uniform finite shattering bounds have already been proved.
-/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω α β : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b d u : Pack Ω}
    {m n k d r s : ℕ} {p : Set (L.Formula (Fin m))} {q : Set (L.Formula (Fin n))} {x : Fin m → Ω}

def Test (φ : L.Formula (α ⊕ β)) (p : α → Ω) (q : β → Ω) :=
  φ.Realize (Sum.elim p q)

theorem test_act {φ : L.Formula (α ⊕ β)} {p : α → Ω} {q : β → Ω} (f : Ω ≃[L] Ω) :
    Test φ (f ∘ p) (f ∘ q) ↔ Test φ p q :=
  (Same.map_elim f.toElementaryEmbedding p q φ).symm

theorem test_pull {φ : L.Formula (α ⊕ β)} {p : α → Ω} {q : β → Ω} (f : Ω ≃[L] Ω) :
    Test φ (f ∘ p) q ↔ Test φ p (f.symm ∘ q) := by
  have e : f ∘ (f.symm ∘ q) = q := funext fun i => f.apply_symm_apply _
  simpa only [e] using test_act (φ := φ) (p := p) (q := f.symm ∘ q) f

theorem test_finite (φ : L.Formula (α ⊕ β)) :
    ∃ (m k : ℕ) (l : Fin m → α) (r : Fin k → β) (ψ : L.Formula (Fin m ⊕ Fin k)),
      ∀ (N : Type) [L.Structure N] (p : α → N) (q : β → N),
        Test φ p q ↔ Holds ψ (p ∘ l) (q ∘ r) := by
  classical
  let s := φ.freeVarFinset
  let a := s.preimage (@Sum.inl α β) Sum.inl_injective.injOn
  let b := s.preimage (@Sum.inr α β) Sum.inr_injective.injOn
  let e := Fintype.equivFin ↥a
  let f := Fintype.equivFin ↥b
  let ren : ↥s → Fin (Fintype.card ↥a) ⊕ Fin (Fintype.card ↥b) := fun i => by
    rcases i with ⟨x|y, h⟩
    · exact Sum.inl (e ⟨x, Finset.mem_preimage.mpr h⟩)
    · exact Sum.inr (f ⟨y, Finset.mem_preimage.mpr h⟩)
  let l : Fin (Fintype.card ↥a) → α := Subtype.val ∘ e.symm
  let r : Fin (Fintype.card ↥b) → β := Subtype.val ∘ f.symm
  refine ⟨_, _, l, r, φ.restrictFreeVar ren, fun N _ p q => ?_⟩
  symm
  apply BoundedFormula.realize_restrictFreeVar (φ := φ) (f := ren)
    (v := Sum.elim (p ∘ l) (q ∘ r)) (Sum.elim p q)
  rintro ⟨x|y, h⟩ <;> simp [ren, l, r]

theorem test_left_fin (φ : L.Formula (Fin m ⊕ β)) :
    ∃ (k : ℕ) (r : Fin k → β) (ψ : L.Formula (Fin m ⊕ Fin k)),
      ∀ (N : Type) [L.Structure N] (p : Fin m → N) (q : β → N),
        Test φ p q ↔ Holds ψ p (q ∘ r) := by
  obtain ⟨n, k, l, r, ψ, hψ⟩ := test_finite φ
  refine ⟨k, r, ψ.relabel (Sum.map l id), fun N _ x b => ?_⟩
  simpa only [Holds, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] using hψ N x b

theorem Tame.factor [Countable α] {u : α → Ω} (h : Tame L (Pack.of u))
    (φ : L.Formula (α ⊕ β)) :
    ∃ (m k d : ℕ) (x : Fin m → Ω) (p : Set (L.Formula (Fin m)))
      (e : Fin k → β) (ψ : L.Formula (Fin m ⊕ Fin k)),
      Realizes p x ∧ ¬Depth (L.completeTheory Ω) p (d+1) ∧
      ∀ (f : Ω ≃[L] Ω) (b : β → Ω),
        Test φ (f ∘ u) b ↔ Holds ψ (f ∘ x) (b ∘ e) := by
  obtain ⟨n, k, l, r, ψ, hψ⟩ := test_finite φ
  have he : Pack.of (u ∘ l) ≤ Pack.of u := Pack.of_le.mpr fun i => ⟨l i, rfl⟩
  obtain ⟨d, m, x, p, hx, hp, hd⟩ := (h.mono he).low (Pack.fin_of _)
  choose j hj using Pack.of_le.mp hx
  have e : x ∘ j = u ∘ l := funext hj
  refine ⟨m, k, d, x, p, r, ψ.relabel (Sum.map j id), hp, hd, fun f b => ?_⟩
  simpa only [Holds, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id,
    Function.comp_assoc, e] using hψ Ω (f ∘ u) b

variable [Nonempty Ω]

theorem Tame.dual [Countable α] {u : α → Ω} (h : Tame L (Pack.of u))
    (φ : L.Formula (α ⊕ β)) :
    ∃ n : ℕ, ∀ F : Fin n → Ω ≃[L] Ω, ¬ ∀ v : Fin n → Prop,
      ∃ b : β → Ω, ∀ i, Test φ (F i ∘ u) b ↔ v i := by
  obtain ⟨m, k, d, x, p, e, ψ, hp, hd, he⟩ := h.factor φ
  obtain ⟨n, hn⟩ := no_dualFull hd ψ
  refine ⟨n, fun F hf => hn (Theory.ModelType.of _ Ω) (fun i => F i ∘ x)
    ⟨fun i => hp.act _, fun v => ?_⟩⟩
  obtain ⟨b, hb⟩ := hf v
  exact ⟨b ∘ e, fun i => (he _ _).symm.trans (hb i)⟩

theorem Tame.primal [Countable α] {u : α → Ω} (h : Tame L (Pack.of u))
    (φ : L.Formula (α ⊕ β)) :
    ∃ n : ℕ, ∀ B : Fin n → β → Ω, ¬ ∀ v : Fin n → Prop,
      ∃ f : Ω ≃[L] Ω, ∀ i, Test φ (f ∘ u) (B i) ↔ v i := by
  obtain ⟨m, k, d, x, p, e, ψ, hp, hd, he⟩ := h.factor φ
  obtain ⟨n, hn⟩ := no_full hd ψ
  refine ⟨n, fun B hb => hn (Theory.ModelType.of _ Ω) (fun i => B i ∘ e) (fun v => ?_)⟩
  obtain ⟨f, hf⟩ := hb v
  exact ⟨f ∘ x, hp.act f, fun i => (he _ _).symm.trans (hf i)⟩

end

/-! ## Uniform rank bounds when each coordinate comes from the given partial type -/

section

open Finset Filter
open scoped BigOperators Classical

variable {ι : Type} {m n d k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {l : ℕ}
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

theorem coordinate_cover (hp : ¬Depth T p (r+1)) (I : Finset ι) :
    ∃ (k d : ℕ) (q : Set (L.Formula (Fin k))) (f : ↥I × Fin m → Fin k),
      ¬Depth T q (d+1) ∧
      ∀ (U : Type) [L.Structure U] (x : ι → Fin m → U), (∀ i ∈ I, Realizes p (x i)) →
        ∃ y, Realizes q y ∧ ∀ i : ↥I, ∀ j, y (f (i, j)) = x i.val j := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, ∅, fun i => False.elim (notMem_empty _ i.1.property), ?_,
      fun U _ _ _ => ⟨Fin.elim0, fun _ h => h.elim, fun i => False.elim (notMem_empty _ i.property)⟩⟩
    rintro ⟨l, ψ, h⟩
    obtain ⟨N, b, hb⟩ := h 2
    obtain ⟨x, _, hx⟩ := hb (fun _ => 0)
    obtain ⟨y, _, hy⟩ := hb (fun _ => 1)
    rw [Subsingleton.elim y x] at hy
    exact (by decide : (1 : Fin 2) ≠ 0) ((hy 0 0).mp ((hx 0 0).mpr rfl))
  | @insert i I hi ih =>
    obtain ⟨k, d, q, f, hq, he⟩ := ih
    let f' (a : ↥(insert i I) × Fin m) : Fin (k+m) :=
      if h : a.1.val = i then Fin.natAdd k a.2 else
        Fin.castAdd m (f (⟨a.1.val, (mem_insert.mp a.1.property).resolve_left h⟩, a.2))
    refine ⟨_, _, _, f', tensor_bound hq hp, ?_⟩
    intro U _ x hx
    obtain ⟨y, hy, hy'⟩ := he U x fun j hj => hx j (mem_insert_of_mem hj)
    refine ⟨_, realizes_tensor.mpr ⟨hy, hx i (mem_insert_self _ _)⟩, fun j a => ?_⟩
    by_cases h : j.val = i
    · simp [f', h]
    unfold f'
    rw [dite_eq_right h, Fin.append_left]
    exact hy' ⟨j.val, (mem_insert.mp j.property).resolve_left h⟩ a

def FromBlocks (p : Set (L.Formula (Fin m))) (f : ι × Fin m → Fin k) :=
  {φ : L.Formula (Fin k) | ∃ i : ι, ∃ ψ ∈ p, φ = Formula.relabel (f ∘ Prod.mk i) ψ}

theorem from_blocks {u : ι × Fin m → Fin k} {x : Fin k → M} :
    Realizes (FromBlocks p u) x ↔ ∀ i, Realizes p (x ∘ u ∘ Prod.mk i) := by
  constructor
  · intro h i φ hφ
    exact Formula.realize_relabel.mp (h _ ⟨i, φ, hφ, rfl⟩)
  rintro h _ ⟨i, φ, hφ, rfl⟩
  exact Formula.realize_relabel.mpr (h i φ hφ)

theorem blocks_bound [Fintype ι] (hp : ¬Depth T p (r+1))
    {u : ι × Fin m → Fin k} (hu : Function.Surjective u) :
    ∃ d, ¬Depth T (FromBlocks p u) (d+1) := by
  obtain ⟨l, d, q, f, hq, he⟩ := coordinate_cover hp (univ : Finset ι)
  choose v hv using hu
  let g (i : Fin k) := f (⟨(v i).1, mem_univ _⟩, (v i).2)
  refine ⟨d, fun hd => hq ?_⟩
  obtain ⟨a, φ, hφ⟩ := hd.uniform (Nat.succ_pos _)
  apply depth_of_grids (φ := φ.relabel (Sum.map g id))
  intro n
  obtain ⟨N, b, hb⟩ := hφ n
  refine ⟨N, b, fun j => ?_⟩
  obtain ⟨x, hx, h⟩ := hb j
  obtain ⟨y, hy, hy'⟩ := he N (fun i => x ∘ u ∘ Prod.mk i)
    (fun i _ => from_blocks.mp hx i)
  have eq : y ∘ g = x := by
    funext i
    exact (hy' ⟨(v i).1, mem_univ _⟩ (v i).2).trans (congrArg x (hv i))
  refine ⟨y, hy, fun i k => ?_⟩
  rw [Holds, Formula.realize_relabel, Sum.elim_comp_map, eq, Function.comp_id]
  exact h i k

end

end
end VC
