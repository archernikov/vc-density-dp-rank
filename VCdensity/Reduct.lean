module

public import VCdensity.Model.Ultraproduct

/-! # Removing the countability hypothesis -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## Expressing a finite guarded grid by one sentence -/

section
variable {γ : Type} {m n k r : ℕ}

namespace Reduct
variable {L : Language.{0, 0}}
variable {M : Type} [L.Structure M]

abbrev Vars (r n k : ℕ) := Fin r × Fin n × Fin k

def place (m : ℕ) (i : Fin r) (j : Fin n) :
    Fin m ⊕ Fin k → (Empty ⊕ Vars r n k) ⊕ Fin m :=
  Sum.elim Sum.inr (fun z => Sum.inl (Sum.inr (i, j, z)))

noncomputable def sentence (φ : L.Formula (Fin m ⊕ Fin k)) (γ : L.Formula (Fin m))
    (r n : ℕ) : L.Sentence :=
  Formula.iExs (Vars r n k) (Formula.iInf fun f : Fin r → Fin n =>
    Formula.iExs (Fin m) ((γ.relabel Sum.inr) ⊓
      Formula.iInf fun i => Formula.iInf fun j =>
        (φ.relabel (place m i j)).iff (if f i = j then ⊤ else ⊥)))

theorem sentence_iff (φ : L.Formula (Fin m ⊕ Fin k)) (γ : L.Formula (Fin m))
    (r n : ℕ) :
    M ⊨ sentence φ γ r n ↔
      ∃ b : Vars r n k → M, ∀ f : Fin r → Fin n, ∃ x : Fin m → M,
        γ.Realize x ∧ ∀ i j, Holds φ x (fun z => b (i, j, z)) ↔ f i = j := by
  rw [Sentence.Realize, sentence, Formula.realize_iExs]
  refine exists_congr fun b => ?_
  rw [Formula.realize_iInf]
  refine forall_congr' fun f => ?_
  rw [Formula.realize_iExs]
  refine exists_congr fun x => ?_
  rw [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_iInf]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [Formula.realize_iInf]
  refine forall_congr' fun j => ?_
  rw [Formula.realize_iff, Formula.realize_relabel, Holds]
  have he (a : Empty → M) : Sum.elim (Sum.elim a b) x ∘ place m i j =
      Sum.elim x (fun z => b (i, j, z)) := by
    funext v
    cases v <;> rfl
  rw [he]
  split <;> simp_all

end Reduct

end

/-! ## Transferring trace bounds and grid obstructions through a language map -/

section
variable {γ : Type} {m n k r : ℕ}

namespace Reduct
variable {L L' : Language.{0, 0}}
variable {T : L.Theory} {p : Set (L.Formula (Fin m))}

def theory (j : L' →ᴸ L) (T : L.Theory) : L'.Theory :=
  {σ | ∀ N : T.ModelType.{0, 0, 0}, N ⊨ j.onSentence σ}

def part (j : L' →ᴸ L) (T : L.Theory) (p : Set (L.Formula (Fin m))) :
    Set (L'.Formula (Fin m)) :=
  {γ | ∀ (N : T.ModelType.{0, 0, 0}) (x : Fin m → N),
    Realizes p x → (j.onFormula γ).Realize x}

variable (j : L' →ᴸ L)

theorem models (N : T.ModelType.{0, 0, 0}) :
    let _ := j.reduct N
    N ⊨ theory j T := by
  let _ := j.reduct N
  exact ⟨fun σ h => (j.realize_onSentence N σ).mp (h N)⟩

theorem lift_growth {φ : L'.Formula (Fin m ⊕ Fin k)} {a : ℝ}
    (h : Growth (theory j T) (part j T p) φ a) : Growth T p (j.onFormula φ) a := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun n hn N b => ?_⟩
  let _ := j.reduct N
  have := models j N
  apply le_trans _ (h n hn (Theory.ModelType.of (theory j T) N) b)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro s hs
  obtain ⟨x, hx, he⟩ := mem_traces.mp hs
  change s ∈ traces (part j T p) φ b
  apply mem_traces.mpr
  exact ⟨x, fun ψ hψ => (j.realize_onFormula ψ).mp (hψ N x hx), fun i =>
    (he i).trans (j.realize_onFormula φ)⟩

theorem reflect {σ : L'.Sentence} (N : (theory j T).ModelType.{0, 0, 0}) (h : N ⊨ σ) :
    ∃ A : T.ModelType.{0, 0, 0}, A ⊨ j.onSentence σ := by
  by_contra! he
  have hn : σ.not ∈ theory j T := by
    intro A
    let _ := j.reduct A
    exact (j.realize_onSentence A σ.not).mpr ((Sentence.realize_not A).mpr
      fun ha => he A ((j.realize_onSentence A σ).mpr ha))
  exact (Sentence.realize_not N).mp (Theory.realize_sentence_of_mem (theory j T) hn) h

theorem grid {φ : L'.Formula (Fin m ⊕ Fin k)} {γ : L'.Formula (Fin m)}
    (hγ : γ ∈ part j T p) (h : Grid (theory j T) (part j T p) φ r n) :
    Grid T {j.onFormula γ} (j.onFormula φ) r n := by
  obtain ⟨N, b, hb⟩ := h
  have hs : N ⊨ sentence φ γ r n := by
    apply (sentence_iff φ γ r n).mpr
    refine ⟨fun t => b t.1 t.2.1 t.2.2, fun f => ?_⟩
    obtain ⟨x, hx, he⟩ := hb f
    exact ⟨x, hx γ hγ, he⟩
  obtain ⟨A, hA⟩ := reflect j N hs
  let _ := j.reduct A
  obtain ⟨a, ha⟩ := (sentence_iff φ γ r n).mp ((j.realize_onSentence A _).mp hA)
  refine ⟨A, fun i u z => a (i, u, z), fun f => ?_⟩
  obtain ⟨x, hx, he⟩ := ha f
  refine ⟨x, ?_, fun i u => (j.realize_onFormula φ).trans (he i u)⟩
  intro ψ hψ
  rw [Set.mem_singleton_iff.mp hψ]
  exact (j.realize_onFormula γ).mpr hx

end Reduct

end

/-! ## Approximation of language maps on finite formulas -/

section
variable {α ι : Type} {n : ℕ}

namespace Reduct
variable {L L' : Language.{0, 0}}

section
variable {J : ι → Language.{0, 0}} {u : Filter ι} (j : L' →ᴸ L) (g : ∀ i, J i →ᴸ L)
    (hf : ∀ (n) (f : L'.Functions n), ∀ᶠ i in u, ∃ b, (g i).onFunction b = j.onFunction f)
    (hr : ∀ (n) (R : L'.Relations n), ∀ᶠ i in u, ∃ b, (g i).onRelation b = j.onRelation R)

include hf in
theorem approximate_term (t : L'.Term α) :
    ∀ᶠ i in u, ∃ s : (J i).Term α, (g i).onTerm s = j.onTerm t := by
  induction t with
  | var x => exact Eventually.of_forall fun _ => ⟨.var x, rfl⟩
  | func f ts ih =>
    filter_upwards [hf _ f, eventually_all.mpr ih] with i ⟨b, hb⟩ hi
    choose ss hs using hi
    refine ⟨.func b ss, ?_⟩
    simp only [LHom.onTerm, hb, hs]

include hf hr in
theorem approximate (φ : L'.BoundedFormula α n) :
    ∀ᶠ i in u, ∃ ψ : (J i).BoundedFormula α n, (g i).onBoundedFormula ψ = j.onBoundedFormula φ := by
  induction φ with
  | falsum => exact Eventually.of_forall fun _ => ⟨.falsum, rfl⟩
  | equal t v =>
    filter_upwards [approximate_term j g hf t, approximate_term j g hf v] with
      i ⟨s, hs⟩ ⟨w, hw⟩
    exact ⟨.equal s w, by simp only [LHom.onBoundedFormula, hs, hw]⟩
  | rel R ts =>
    filter_upwards [hr _ R, eventually_all.mpr (fun l => approximate_term j g hf (ts l))]
      with i ⟨b, hb⟩ hi
    choose ss hs using hi
    refine ⟨.rel b ss, ?_⟩
    simp only [LHom.onBoundedFormula, hb, Function.comp_def, hs]
  | imp φ ψ ih jk =>
    filter_upwards [ih, jk] with i ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨.imp a b, by simp only [LHom.onBoundedFormula, ha, hb]⟩
  | all φ ih =>
    filter_upwards [ih] with i ⟨a, ha⟩
    exact ⟨.all a, by simp only [LHom.onBoundedFormula, ha]⟩
end

end Reduct

end

/-! ## Finite symbol support and increasing unions of sublanguages -/

section
variable {α : Type} {n : ℕ}

namespace Reduct
variable {L : Language.{0, 0}}

def sub (s : Set L.Symbols) : Language.{0, 0} where
  Functions n := {f : L.Functions n // Sum.inl ⟨n, f⟩ ∈ s}
  Relations n := {R : L.Relations n // Sum.inr ⟨n, R⟩ ∈ s}

def incl (s : Set L.Symbols) : sub s →ᴸ L where
  onFunction _ f := f.val
  onRelation _ R := R.val

theorem countable {s : Set L.Symbols} (hs : s.Countable) : Countable (sub s).Symbols := by
  have : Countable ↥s := hs.to_subtype
  let f : (sub s).Symbols → ↥s
    | .inl ⟨n, a⟩ => ⟨.inl ⟨n, a.val⟩, a.property⟩
    | .inr ⟨n, b⟩ => ⟨.inr ⟨n, b.val⟩, b.property⟩
  apply Function.Injective.countable (f := f)
  rintro (⟨n, ⟨a, ha⟩⟩|⟨n, ⟨a, ha⟩⟩) (⟨l, ⟨b, hb⟩⟩|⟨l, ⟨b, hb⟩⟩) h <;>
    cases h <;> rfl

def Uses (s : Set L.Symbols) (φ : L.Formula α) := ∃ ψ, (incl s).onFormula ψ = φ

theorem Uses.mono {s t : Set L.Symbols} {φ : L.Formula α} (h : Uses s φ)
    (hst : s ⊆ t) : Uses t φ := by
  obtain ⟨ψ, rfl⟩ := h
  let j : sub s →ᴸ sub t :=
    ⟨fun _ f => ⟨f.val, hst f.property⟩, fun _ R => ⟨R.val, hst R.property⟩⟩
  refine ⟨j.onFormula ψ, ?_⟩
  unfold LHom.onFormula
  exact (congrFun (LHom.comp_onBoundedFormula (incl t) j) ψ).symm

theorem support (φ : L.Formula α) : ∃ s : Finset L.Symbols, Uses (↑s) φ := by
  have h := approximate (u := atTop) (LHom.id L)
    (fun s : Finset L.Symbols => incl (L := L) ↑s)
    (fun n f => (eventually_ge_atTop ({Sum.inl ⟨n, f⟩} : Finset L.Symbols)).mono
      (fun _ h => ⟨⟨f, h (mem_singleton_self _)⟩, rfl⟩))
    (fun n R => (eventually_ge_atTop ({Sum.inr ⟨n, R⟩} : Finset L.Symbols)).mono
      (fun _ h => ⟨⟨R, h (mem_singleton_self _)⟩, rfl⟩)) φ
  rw [LHom.id_onBoundedFormula] at h
  exact h.exists

theorem stage {s : ℕ → Set L.Symbols} (hs : Monotone s)
    (φ : (sub (⋃ i, s i)).Formula α) :
    ∃ i, Uses (s i) ((incl (⋃ i, s i)).onFormula φ) := by
  apply Eventually.exists (f := (atTop : Filter ℕ))
  refine approximate (incl (⋃ i, s i)) (fun i => incl (s i)) ?_ ?_ φ
  · intro n f
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp f.property
    exact (eventually_ge_atTop i).mono fun _ h => ⟨⟨f.val, hs h hi⟩, rfl⟩
  · intro n R
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp R.property
    exact (eventually_ge_atTop i).mono fun _ h => ⟨⟨R.val, hs h hi⟩, rfl⟩

end Reduct

end

/-! ## Closing a countable sublanguage under a choice of guards -/

section
variable {α : Type} {m k : ℕ}

namespace Reduct
variable {L : Language.{0, 0}}

/-- Preserve one test while closing under one rule which associates a
guard in the object variables to every partitioned formula. The rule
can depend on the full type and theory in the original language. -/
theorem closure (φ : L.Formula α)
    (F : ∀ k : ℕ, L.Formula (Fin m ⊕ Fin k) → L.Formula (Fin m)) :
    ∃ s : Set L.Symbols, s.Countable ∧ Uses s φ ∧
      ∀ (k : ℕ) (ψ : (sub s).Formula (Fin m ⊕ Fin k)),
        Uses s (F k ((incl s).onFormula ψ)) := by
  choose D hD using fun k ψ => support (F k ψ)
  let step (t : Set L.Symbols) := t ∪
    ⋃ (k : ℕ) (ψ : (sub t).Formula (Fin m ⊕ Fin k)), (↑(D k ((incl t).onFormula ψ)) : Set L.Symbols)
  obtain ⟨b, hb⟩ := support φ
  let s : ℕ → Set L.Symbols := Nat.rec ↑b fun _ => step
  have hs : Monotone s := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have hc : ∀ i, (s i).Countable := by
    intro i
    induction i with
    | zero => exact b.countable_toSet
    | succ i ih =>
      have := countable ih
      exact ih.union (Set.countable_iUnion fun _ =>
        Set.countable_iUnion fun _ => Finset.countable_toSet _)
  refine ⟨⋃ i, s i, Set.countable_iUnion hc, hb.mono (Set.subset_iUnion s 0), ?_⟩
  intro k ψ
  obtain ⟨i, θ, hθ⟩ := stage hs ψ
  rw [← hθ]
  apply (hD k ((incl (s i)).onFormula θ)).mono
  apply Set.Subset.trans _ (Set.subset_iUnion s (i+1))
  exact fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨θ, h⟩⟩)

end Reduct

end

/-! ## A countable reduct preserving an upper rank bound -/

section
variable {α γ : Type} {m n k r : ℕ}

namespace Reduct
variable {L : Language.{0, 0}}
variable {T : L.Theory} {p : Set (L.Formula (Fin m))}

/-- Keep one test and the upper rank bound. Simply restricting p to an
arbitrary smaller language need not keep the latter. -/
theorem preserve (hr : ¬Depth T p (r+1)) (φ : L.Formula α) :
    ∃ s : Set L.Symbols, s.Countable ∧ Uses s φ ∧
      ¬Depth (theory (incl s) T) (part (incl s) T p) (r+1) := by
  choose n _ hn using fun k (ψ : L.Formula (Fin m ⊕ Fin k)) => no_grid hr ψ
  choose S hS using fun k ψ => finite_grid_fragment (hn k ψ)
  obtain ⟨s, hc, hu, hg⟩ := closure φ (fun k ψ => fragment (S k ψ))
  refine ⟨s, hc, hu, fun hd => ?_⟩
  obtain ⟨k, ψ, hψ⟩ := hd.uniform (by omega)
  obtain ⟨γ, hγ⟩ := hg k ψ
  have hm : γ ∈ part (incl s) T p := by
    intro N x hx
    rw [hγ]
    exact hx.fragment _
  have h := grid (incl s) hm (hψ (n k ((incl s).onFormula ψ)))
  rw [hγ] at h
  exact hS _ _ h

end Reduct

end

end
end VC
