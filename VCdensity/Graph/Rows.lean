module

public import VCdensity.Graph.Tests

/-! # Adding rows of bounded multiplicity -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## Comparing arbitrary choices in disjoint ordered blocks -/

section
variable {α β : Type} {m d k : ℕ}

variable {L : Language.{0, 0}}

variable {M : Type} [L.Structure M]

open Limit
variable {C : α → M} {e : ℕ → Fin m → M} {x : Fin m → M}

theorem Flat.on_finite [LinearOrder β] [Finite β]
    (h : Flat L C x e) {f g : β → ℕ} (hf : StrictMono f) (hg : StrictMono g) :
    Same L (Sum.elim x (extras C (e ∘ f))) (Sum.elim x (extras C (e ∘ g))) := by
  let _ := Fintype.ofFinite β
  let a := (univ : Finset β).orderEmbOfFin rfl
  have hh := h.same (hf.comp a.strictMono) (hg.comp a.strictMono)
  apply hh.of_rel
  rintro (i|i|⟨j, i⟩)
  · exact ⟨.inl i, rfl, rfl⟩
  · exact ⟨.inr (.inl i), rfl, rfl⟩
  have hj : j ∈ Set.range a := by unfold a; rw [range_orderEmbOfFin]; exact mem_univ _
  obtain ⟨t, rfl⟩ := hj
  exact ⟨.inr (.inr (t, i)), rfl, rfl⟩

def jumpIndex (w j i : ℕ) := j*w+i

theorem jumpIndex_mono (w j : ℕ) : StrictMono (jumpIndex w j) :=
  fun _ _ h => Nat.add_lt_add_left h _

def blockRead (w : ℕ) (a : Fin d → ℕ) (f : Fin d → Fin k → ℕ) (i : Fin d ×ₗ Fin k) :=
  jumpIndex w (a (ofLex i).1) (f (ofLex i).1 (ofLex i).2)

theorem blockRead_mono {w : ℕ} {a : Fin d → ℕ} {f : Fin d → Fin k → ℕ}
    (ha : StrictMono a) (hf : ∀ i, StrictMono (f i)) (hw : ∀ i j, f i j < w) :
    StrictMono (blockRead w a f) := by
  intro i j hij
  unfold blockRead jumpIndex
  rcases Prod.Lex.lt_iff.mp hij with h|⟨h, h'⟩
  · have hh := Nat.mul_le_mul_right w (show a (ofLex i).1 + 1 ≤ a (ofLex j).1 from ha h)
    rw [Nat.succ_mul] at hh
    have hu := hw (ofLex i).1 (ofLex i).2
    omega
  rw [h]
  exact Nat.add_lt_add_left (hf _ h') _

theorem strict_many (s : Finset ℕ) (hd : d ≤ s.card) :
    ∃ a : Fin d → ℕ, StrictMono a ∧ ∀ i, a i ∈ s :=
  ⟨_, (s.orderEmbOfFin rfl).strictMono.comp
    (show StrictMono (Fin.castLE hd) from fun _ _ h => h), fun _ => s.orderEmbOfFin_mem _ _⟩

end

/-! ## Transferring a list of truth values to fixed blocks -/

section
variable {α : Type} {m d k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

open Limit
variable [Countable L.Symbols] [Countable α] {p : Set (L.Formula (Fin m))} {C : α → model F N}
    {e : ℕ → Fin m → model F N} {x y : Fin m → model F N} {w : ℕ}

theorem Flat.transfer (h : Flat L C y e) (hf : F.toFilter ≤ atTop)
    (hx : Realizes p x) (ψ : L.Formula (Fin m ⊕ (α ⊕ Fin k × Fin m)))
    {a : Fin d → ℕ} {f g : Fin d → Fin k → ℕ} (ha : StrictMono a)
    (h₁ : ∀ i, StrictMono (f i)) (h₂ : ∀ i j, f i j < w)
    (h₃ : ∀ i, StrictMono (g i)) (h₄ : ∀ i j, g i j < w) :
    ∃ z, Realizes p z ∧ ∀ i,
      Test ψ z (extras C (e ∘ jumpIndex w (a i) ∘ g i)) ↔
        Test ψ x (extras C (e ∘ jumpIndex w (a i) ∘ f i)) := by
  let : Finite (Fin d ×ₗ Fin k) := Finite.of_injective ofLex ofLex.injective
  have he := h.on_finite (blockRead_mono ha h₁ h₂) (blockRead_mono ha h₃ h₄)
  obtain ⟨z, hz⟩ := Limit.copy hf he x
  refine ⟨z, hx.same hz.left, fun i => ?_⟩
  have hh : Same L (Sum.elim x (extras C (e ∘ jumpIndex w (a i) ∘ f i)))
      (Sum.elim z (extras C (e ∘ jumpIndex w (a i) ∘ g i))) := by
    apply hz.of_rel
    rintro (u|u|⟨j, u⟩)
    · exact ⟨.inl u, rfl, rfl⟩
    · exact ⟨.inr (.inr (.inl u)), rfl, rfl⟩
    exact ⟨.inr (.inr (.inr (toLex (i, j), u))), rfl, rfl⟩
  exact (hh ψ).symm

theorem Flat.full (h : Flat L C y e) (hf : F.toFilter ≤ atTop)
    (hx : Realizes p x) (s : Check L m α)
    (hw : ∀ i, s.2.2.1.val i < w ∧ s.2.2.2.val i < w)
    {a : Fin d → ℕ} (ha : StrictMono a)
    (ht : ∀ i, ¬ passesCheck s C x (e ∘ jumpIndex w (a i))) (P : Fin d → Prop) :
    ∃ z, Realizes p z ∧ ∀ i,
      Test s.2.1 z (extras C (e ∘ jumpIndex w (a i) ∘ s.2.2.1.val)) ↔ P i := by
  let Q i := Test s.2.1 x (extras C (e ∘ jumpIndex w (a i) ∘ s.2.2.1.val))
  let f i := if Q i ↔ P i then s.2.2.1.val else s.2.2.2.val
  have h₁ (i) : StrictMono (f i) := by
    unfold f; split
    · exact s.2.2.1.property
    exact s.2.2.2.property
  have h₂ (i j) : f i j < w := by
    unfold f; split
    · exact (hw j).1
    exact (hw j).2
  obtain ⟨z, hz, hh⟩ := h.transfer hf hx s.2.1 ha h₁ h₂ (fun _ => s.2.2.1.property)
    (fun _ j => (hw j).1)
  refine ⟨z, hz, fun i => (hh i).trans ?_⟩
  unfold f
  split
  · assumption
  rename_i he
  have hh' : ¬(Q i ↔ Test s.2.1 x (extras C (e ∘ jumpIndex w (a i) ∘ s.2.2.2.val))) :=
    ht i
  tauto

end

/-! ## Bounded multiplicity of indiscernibility failures -/

section
variable {α : Type} {m d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

open Limit
variable [Countable L.Symbols] [Countable α] {p : Set (L.Formula (Fin m))} {C : α → model F N}
    {e : ℕ → Fin m → model F N} {x y : Fin m → model F N} {w : ℕ}

def Fits (w : ℕ) (s : Check L m α) :=
  ∀ i, s.2.2.1.val i < w ∧ s.2.2.2.val i < w

omit [Countable L.Symbols] [Countable α] in
theorem check_width (S : Finset (Check L m α)) : ∃ w : ℕ, ∀ s ∈ S, Fits w s := by
  let l (s : Check L m α) := univ.sup s.2.2.1.val + univ.sup s.2.2.2.val
  refine ⟨S.sup l + 1, fun s hs i => ?_⟩
  have hn := le_sup (f := l) hs
  unfold l at hn ⊢
  have hl := le_sup (f := s.2.2.1.val) (mem_univ i)
  have hr := le_sup (f := s.2.2.2.val) (mem_univ i)
  omega

theorem Flat.bound_one (h : Flat L C y e) (hf : F.toFilter ≤ atTop)
    (hr : ¬Depth T p r) (s : Check L m α) (hw : Fits w s) :
    ∃ d : ℕ, ∀ z : Fin m → model F N, Realizes p z → ∀ t : Finset ℕ,
      (∀ j ∈ t, ¬passesCheck s C z (e ∘ jumpIndex w j)) → t.card ≤ d := by
  obtain ⟨k, b, ψ, hψ⟩ := test_left_fin s.2.1
  obtain ⟨d, hd⟩ := no_full hr ψ
  refine ⟨d, fun z hz t ht => ?_⟩
  by_contra! hn
  obtain ⟨a, ha, he⟩ := strict_many t hn.le
  let B i := extras C (e ∘ jumpIndex w (a i) ∘ s.2.2.1.val)
  apply hd (model F N) (fun i => B i ∘ b)
  intro P
  obtain ⟨x, hx, hh⟩ := h.full hf hz s hw ha (fun i => ht _ (he i)) P
  exact ⟨x, hx, fun i => (hψ _ _ _).symm.trans (hh i)⟩

theorem Flat.bound (h : Flat L C y e) (hf : F.toFilter ≤ atTop)
    (hr : ¬Depth T p r) (S : Finset (Check L m α)) (hw : ∀ s ∈ S, Fits w s) :
    ∃ d : ℕ, ∀ z : Fin m → model F N, Realizes p z → ∀ t : Finset ℕ,
      (∀ j ∈ t, ∃ s ∈ S, ¬ passesCheck s C z (e ∘ jumpIndex w j)) → t.card ≤ d := by
  choose d hd using fun s : ↥S => h.bound_one hf hr s.val (hw s.val s.property)
  refine ⟨∑ s, d s, fun z hz t ht => ?_⟩
  let u (s : ↥S) := t.filter fun j => ¬passesCheck s.val C z (e ∘ jumpIndex w j)
  have he : t ⊆ univ.biUnion u := by
    intro j hj
    obtain ⟨s, hs, hh⟩ := ht j hj
    exact mem_biUnion.mpr ⟨⟨s, hs⟩, mem_univ _, mem_filter.mpr ⟨hj, hh⟩⟩
  apply ((card_le_card he).trans card_biUnion_le).trans
  exact sum_le_sum fun s _ => hd s z hz _ (fun _ h => (mem_filter.mp h).2)

end

/-! ## Rows with a uniform bound on multiplicity -/

section
variable {α β : Type} {m d k : ℕ}

variable {L : Language.{0, 0}}

variable {M : Type} [L.Structure M] {p : Set (L.Formula (Fin m))}

open Limit
variable {C : α → M} {e : ℕ → Fin m → M} {x y : Fin m → M}

variable {φ : Relator L m α}

structure TestRow (L : Language.{0, 0}) (M : Type) (m : ℕ) where
  k : ℕ
  φ : L.Formula (Fin m ⊕ Fin k)
  b : ℕ → Fin k → M

def TestRow.holds (R : TestRow L M m) (x : Fin m → M) (j : ℕ) := Holds R.φ x (R.b j)

def TestRow.overBase (R : TestRow L M m) (C : α → M) :=
  ∀ j a, R.b j a ∈ Set.range C

def TestRow.bounded (R : TestRow L M m) (p : Set (L.Formula (Fin m))) :=
  ∃ d : ℕ, ∀ x, Realizes p x → ∀ s : Finset ℕ, (∀ j ∈ s, R.holds x j) → s.card ≤ d

theorem TestRow.transfer {R : TestRow L M m} (h : R.overBase C)
    (he : Same L (Sum.elim x C) (Sum.elim y C)) (j : ℕ) :
    R.holds x j ↔ R.holds y j := by
  have hh : Same L (Sum.elim x (R.b j)) (Sum.elim y (R.b j)) := by
    apply he.of_rel
    rintro (i|a)
    · exact ⟨.inl i, rfl, rfl⟩
    obtain ⟨i, hi⟩ := h j a
    exact ⟨.inr i, hi.symm, hi.symm⟩
  exact hh R.φ

def reading (ψ : L.Formula (Fin m ⊕ (α ⊕ Fin k × Fin m))) (f : Fin k → ℕ) :
    L.Formula (Fin m ⊕ (α ⊕ ℕ × Fin m)) :=
  ψ.relabel (Sum.map id (Sum.map id (Prod.map f id)))

theorem test_reading (ψ : L.Formula (Fin m ⊕ (α ⊕ Fin k × Fin m))) (f : Fin k → ℕ) :
    Test (reading ψ f) x (extras C e) ↔ Test ψ x (extras C (e ∘ f)) := by
  unfold Test reading
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with a | b | ⟨j, c⟩ <;> rfl

noncomputable def dissent (S : Finset (Check L m α)) :
    L.Formula (Fin m ⊕ (α ⊕ ℕ × Fin m)) :=
  Formula.iSup fun s : ↥S => ((reading s.val.2.1 s.val.2.2.1.val).iff
    (reading s.val.2.1 s.val.2.2.2.val)).not

theorem test_dissent (S : Finset (Check L m α)) :
    Test (dissent S) x (extras C e) ↔ ∃ s ∈ S, ¬passesCheck s C x e := by
  unfold Test dissent
  rw [Formula.realize_iSup]
  simp_rw [Formula.realize_not, Formula.realize_iff]
  change (∃ s : ↥S, ¬ (Test (reading s.val.2.1 s.val.2.2.1.val) x (extras C e) ↔
    Test (reading s.val.2.1 s.val.2.2.2.val) x (extras C e))) ↔ _
  simp only [test_reading, passesCheck, Subtype.exists]
  exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h⟩⟩

theorem row_from (ψ : L.Formula (Fin m ⊕ β)) (b : ℕ → β → M) (C : α → M)
    (hb : ∀ j i, b j i ∈ Set.range C) :
    ∃ R : TestRow L M m, R.overBase C ∧ ∀ x j, R.holds x j ↔ Test ψ x (b j) := by
  obtain ⟨k, g, ψ', hψ⟩ := test_left_fin ψ
  exact ⟨⟨_, ψ', fun j => b j ∘ g⟩, fun j a => hb j (g a), fun x j => (hψ M x (b j)).symm⟩

end

/-! ## All choices of the existing rows inside a ball -/

section
variable {α : Type} {m d r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {M : Type} [L.Structure M] {p : Set (L.Formula (Fin m))}

open Limit
variable {C : α → M} {x y : Fin m → M}

variable {φ : Relator L m α}

def Serves (A : Fin d → TestRow L M m) (p : Set (L.Formula (Fin m)))
    (D : (Fin m → M) → (Fin m → M) → Prop) (r : ℕ) (x : Fin m → M) :=
  ∀ j : Fin d → ℕ, ∃ z, Realizes p z ∧ Route D r x z ∧ ∀ i, (A i).holds z (j i)

theorem move_route (φ : Relator L m α) (r : ℕ) {x' y' : Fin m → M}
    (he : Same L (Sum.elim y (Sum.elim x C)) (Sum.elim y' (Sum.elim x' C))) :
    Route (Edge φ C) r x y ↔ Route (Edge φ C) r x' y' := by
  rw [← Relator.power_edge]
  have h : Same L (Sum.elim x (Sum.elim C y)) (Sum.elim x' (Sum.elim C y')) := by
    apply he.of_rel
    rintro (i|i|i)
    · exact ⟨.inr (.inl i), rfl, rfl⟩
    · exact ⟨.inr (.inr i), rfl, rfl⟩
    exact ⟨.inl i, rfl, rfl⟩
  exact h (φ.power r)

theorem Serves.move [Countable L.Symbols] [Countable α] (hf : F.toFilter ≤ atTop)
    {C : α → model F N} {A : Fin d → TestRow L (model F N) m} {x y : Fin m → model F N}
    (h : Serves A p (Edge φ C) r x)
    (hc : ∀ i, (A i).overBase C)
    (he : Same L (Sum.elim x C) (Sum.elim y C)) : Serves A p (Edge φ C) r y := by
  intro j
  obtain ⟨z, hz, hz', hh⟩ := h j
  obtain ⟨z', he'⟩ := Limit.copy hf he z
  have hs : Same L (Sum.elim z C) (Sum.elim z' C) := by
    apply he'.of_rel
    rintro (i|i)
    · exact ⟨.inl i, rfl, rfl⟩
    exact ⟨.inr (.inr i), rfl, rfl⟩
  exact ⟨z', hz.same he'.left, (move_route φ r he').mp hz', fun i =>
    (TestRow.transfer (hc i) hs _).mp (hh i)⟩

theorem Serves.prepend {A : Fin d → TestRow L M m} {R : TestRow L M m}
    {D : (Fin m → M) → (Fin m → M) → Prop}
    (h : ∀ j : Fin d → ℕ, ∀ a : ℕ, ∃ z, Realizes p z ∧ Route D r x z ∧
      (∀ i, (A i).holds z (j i)) ∧ R.holds z a) :
    Serves (Fin.cons R A) p D r x := by
  intro j
  obtain ⟨z, hz, he, ha, hr⟩ := h (j ∘ Fin.succ) (j 0)
  refine ⟨z, hz, he, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa
  | succ i => simpa using ha i

end

/-! ## Adding a row while increasing the radius -/

section
variable {α : Type} {m d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

open Limit
variable [Countable L.Symbols] [Countable α] {p : Set (L.Formula (Fin m))} {C : α → model F N}
    {e : ℕ → Fin m → model F N} {x y : Fin m → model F N} {w : ℕ}

variable {A : Fin d → TestRow L (model F N) m} {φ : Relator L m α} {z : Fin m → model F N}

theorem Flat.shift (h : Flat L C y e) (hf : F.toFilter ≤ atTop)
    (w j : ℕ) (x : Fin m → model F N) :
    ∃ z, Same L (Sum.elim x (Sum.elim y C)) (Sum.elim z (Sum.elim y C)) ∧
      Same L (Sum.elim x (extras C e)) (Sum.elim z (extras C (e ∘ jumpIndex w j))) := by
  obtain ⟨z, hz⟩ := Limit.copy hf (h.all strictMono_id (jumpIndex_mono w j)) x
  refine ⟨z, hz.of_rel ?_, hz.of_rel ?_⟩
  · rintro (a|a|a)
    · exact ⟨.inl a, rfl, rfl⟩
    · exact ⟨.inr (.inl a), rfl, rfl⟩
    exact ⟨.inr (.inr (.inl a)), rfl, rfl⟩
  rintro (a|a)
  · exact ⟨.inl a, rfl, rfl⟩
  exact ⟨.inr (.inr a), rfl, rfl⟩

def expandRadius (r : ℕ) := r + (r + (1+r))

theorem Flat.insert_row (h : Flat L C y e) (hf : F.toFilter ≤ atTop)
    (hr : ¬Depth T p k) (hg : Graph (Edge φ C)) (hx : Edge φ C x z)
    (hy : Route (Edge φ C) r z y)
    (hc : ∀ i, (A i).overBase C) (ha : Serves A p (Edge φ C) r x)
    (S : Finset (Check L m α))
    (hS : ∀ a, Route (Edge φ C) r x a → ∃ s ∈ S, ¬passesCheck s C a e) :
    ∃ R : TestRow L (model F N) m, R.overBase (extras C e) ∧ R.bounded p ∧
      Serves (Fin.cons R A) p (Edge φ C) (expandRadius r) z := by
  obtain ⟨w, hw⟩ := check_width S
  obtain ⟨K, hK⟩ := h.bound hf hr S hw
  let B j := extras C (e ∘ jumpIndex w j)
  have hb (j i) : B j i ∈ Set.range (extras C e) := by
    rcases i with a | ⟨a, b⟩
    · exact ⟨.inl a, rfl⟩
    exact ⟨.inr (jumpIndex w j a, b), rfl⟩
  obtain ⟨R, hR, he⟩ := row_from (dissent S) B (extras C e) hb
  refine ⟨R, hR, ⟨K, fun a h₀ t ht => hK a h₀ t (fun i hi =>
    (test_dissent _).mp ((he a i).mp (ht i hi)))⟩, Serves.prepend ?_⟩
  intro g j
  obtain ⟨a, ha₀, ha', hh⟩ := ha g
  have hd := (hy.rev hg).add ((Route.one (hg.rev hx)).add ha')
  obtain ⟨a', he₀, he₁⟩ := h.shift hf w j a
  have he₂ : Same L (Sum.elim a C) (Sum.elim a' C) := by
    apply he₁.of_rel
    rintro (i|i)
    · exact ⟨.inl i, rfl, rfl⟩
    exact ⟨.inr (.inl i), rfl, rfl⟩
  refine ⟨a', ha₀.same he₀.left, hy.add ((move_route φ _ he₀).mp hd),
    fun i => (TestRow.transfer (hc i) he₂ _).mp (hh i), (he a' j).mpr ?_⟩
  exact (he₁ (dissent S)).mp ((test_dissent S).mpr (hS a ha'))

end

/-! ## Preserving all previous choices on a new large set -/

section
variable {α β γ : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {M : Type} [L.Structure M] {p : Set (L.Formula (Fin m))}

open Limit
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin m → N n}
    {V : ∀ n, Finset (X n)} {C : ∀ n, α → N n} {φ : Relator L m α} {H : ℕ → ℝ}

variable {e : ∀ n, ℕ → Fin m → N n} {x : ∀ n, Fin m → N n}

open Real
variable {U : ∀ n, Finset (X n)} {G : ℕ → ℝ} {ψ : Relator L m α}

variable [Countable L.Symbols] [Countable α] {A : Fin d → TestRow L (model F N) m} {a b R : ℕ}

theorem Criterion.less {D E : β → β → Prop} [Fintype γ]
    {Z : γ → β} {V : Finset γ} {h w : ℝ}
    (h₀ : Criterion D E Z V R k n h w) (hg : Graph D) (hr : r ≤ R) :
    Criterion D E Z V r k n h w := by
  intro U hu hm F hh
  obtain ⟨e, y, he, h⟩ := h₀ U hu hm F hh
  refine ⟨e, y, he, fun i => ?_⟩
  obtain ⟨g, hg', hs, hd, hc⟩ := h i
  exact ⟨g, hg', hs, hd, fun z hz => hc _ (hz.mono hg hr)⟩

omit [Countable L.Symbols] [Countable α] in
theorem insert_over {e : ℕ → Fin m → M} {C : α → M} {A : Fin d → TestRow L M m}
    {Q : TestRow L M m} (h : ∀ i, (A i).overBase C ∧ (A i).bounded p)
    (hQ : Q.overBase (extras C e)) (hQ' : Q.bounded p) :
    ∀ i, ((Fin.cons Q A : Fin (d+1) → TestRow L M m) i).overBase (extras C e) ∧ ((Fin.cons Q A : Fin (d+1) → TestRow L M m) i).bounded p := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using And.intro hQ hQ'
  | succ i =>
    simp only [Fin.cons_succ]
    refine ⟨fun j a => ?_, (h i).2⟩
    obtain ⟨t, he⟩ := (h i).1 j a
    exact ⟨.inl t, he⟩

theorem advance (hf : F.toFilter ≤ atTop) (hr : ¬ Depth T p b)
    (hu : Pool F U V G) (hh : Tendsto H F.toFilter atTop)
    (hg : ∀ᶠ n in F.toFilter, Graph (Edge φ (C n)))
    (hg' : ∀ᶠ n in F.toFilter, Graph (Edge ψ (C n)))
    (hc : ∀ b : ℕ, ∀ᶠ n in F.toFilter,
      Criterion (Edge φ (C n)) (Edge ψ (C n)) (Z n) (V n) r k b (G n) (H n/2))
    (hb : ∀ i, (A i).overBase (tuple F N C) ∧ (A i).bounded p)
    (ha : ∀ x : ∀ n, X n, (∀ᶠ n in F.toFilter, x n ∈ U n) →
      Serves A p (Edge φ (tuple F N C)) r (vertex F N Z x)) :
    ∃ (A' : Fin (d+1) → TestRow L (model F N) m) (U' : ∀ n, Finset (X n))
      (e : ∀ n, ℕ → Fin m → N n),
      Pool F U' V H ∧
      (∀ i, (A' i).overBase (tuple F N fun n => extras (C n) (e n)) ∧ (A' i).bounded p) ∧
      (∀ x : ∀ n, X n, (∀ᶠ n in F.toFilter, x n ∈ U' n) →
        Serves A' p (Edge φ (tuple F N C)) (expandRadius r) (vertex F N Z x)) := by
  obtain ⟨e, u, x, y, hu', hx, hD, hy, hf', hz⟩ := first_change hf hu hh hg hg' hc
  obtain ⟨S, hS⟩ := flat_block hf hz
  obtain ⟨Q, hQ, hQ', hs⟩ := hf'.insert_row hf hr (limit_graph hg) hD hy
    (fun i => (hb i).1) (ha u hu') S hS
  obtain ⟨U', hU', hU⟩ := hx.pool hf
  have h₀ := insert_over hb hQ hQ'
  refine ⟨Fin.cons Q A, U', e, hU', by rw [limit_extras]; exact h₀, fun v hv => ?_⟩
  have he := hU v hv
  rw [limit_extras] at he
  have he' : Edge (φ.extend (Sum.inl : α → α ⊕ ℕ × Fin m))
      (extras (tuple F N C) (seqTuple F N e)) = Edge φ (tuple F N C) := by
    rw [Relator.extend_edge]; rfl
  rw [← he'] at hs ⊢
  exact hs.move hf (fun i => (h₀ i).1) he

end

/-! ## Iterating the row construction over all levels -/

section
variable {α β : Type} {m n d k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {p : Set (L.Formula (Fin m))}

open Limit
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin m → N n}
    {V W : ∀ n, Finset (X n)} {C : ∀ n, α → N n} {φ : Relator L m α} {H : ℕ → ℝ}

variable {e : ∀ n, ℕ → Fin m → N n} {x : ∀ n, Fin m → N n}

open Real
variable {U : ∀ n, Finset (X n)}

variable [Countable L.Symbols] [Countable α] {A : Fin d → TestRow L (model F N) m} {a b o R : ℕ}
    {P : ℕ → ℕ → ℝ}

variable {D : ∀ n, (Fin m → N n) → (Fin m → N n) → Prop}

def reachRadius : ℕ → ℕ
  | 0 => 0
  | n+1 => expandRadius (reachRadius n)

theorem radius_mono : Monotone reachRadius := by
  apply monotone_nat_of_le_succ
  intro i
  rw [reachRadius]
  unfold expandRadius; omega

def Prepared (F : Ultrafilter ℕ) (N : ℕ → T.ModelType.{0, 0, 0})
    (p : Set (L.Formula (Fin m))) (D : ∀ n, (Fin m → N n) → (Fin m → N n) → Prop)
    (Z : ∀ n, X n → Fin m → N n) (V : ∀ n, Finset (X n))
    (o d : ℕ) (H : ℕ → ℝ) :=
  ∃ (α : Type) (_ : Countable α) (C : ∀ n, α → N n) (φ : Relator L m α)
    (A : Fin d → TestRow L (model F N) m) (U : ∀ n, Finset (X n)),
    (∀ n, Edge φ (C n) = D n) ∧ Pool F U V H ∧
    (∀ i, (A i).overBase (tuple F N C) ∧ (A i).bounded p) ∧
    ∀ x : ∀ n, X n, (∀ᶠ n in F.toFilter, x n ∈ U n) →
      Serves A p (Edge (φ.power o) (tuple F N C)) (reachRadius d) (vertex F N Z x)

theorem Prepared.succ (hf : F.toFilter ≤ atTop) (hr : ¬Depth T p b)
    (hs : Schedule F D Z W V b (reachRadius b) o P)
    (hg : ∀ᶠ n in F.toFilter, Graph (D n))
    (hd : d < b) (h : Prepared F N p D Z V o d (P (b-d))) :
    Prepared F N p D Z V o (d+1) (P (b-(d+1))) := by
  obtain ⟨β, _, B, θ, R, Y, hB, hy, hR, he⟩ := h
  let i := b-(d+1)
  have hi : i < b := by omega
  obtain ⟨a, k, hk⟩ := hs.tests i hi
  have hg' (l : ℕ) : ∀ᶠ n in F.toFilter, Graph (Edge (θ.power l) (B n)) := by
    simp only [Relator.power_edge, hB]
    exact hg.mono fun _ h => h.power _
  have hc (l : ℕ) : ∀ᶠ n in F.toFilter, Criterion (Edge (θ.power o) (B n))
      (Edge (θ.power a) (B n)) (Z n) (V n) (reachRadius d) k l (P (b-d) n) (P i n/2) := by
    simp only [Relator.power_edge, hB, show b-d = i+1 by omega]
    exact ((hk l).and hg).mono fun n h => h.1.less (h.2.power o) (radius_mono hd.le)
  obtain ⟨A', U', e, hu', ha', h'⟩ :=
    advance hf hr hy (hs.grows i hi.le) (hg' o) (hg' a) hc hR he
  let C' n := extras (B n) (e n)
  let φ' := θ.extend (Sum.inl : β → β ⊕ ℕ × Fin m)
  refine ⟨_, inferInstance, C', φ', A', U', fun n => ?_, hu', ha', fun x hx => ?_⟩
  · rw [show φ' = θ.extend (Sum.inl : β → β ⊕ ℕ × Fin m) from rfl, Relator.extend_edge]
    exact hB n
  have hq : Edge φ' (tuple F N C') = Edge θ (tuple F N B) := by
    unfold φ' C'
    rw [limit_extras, Relator.extend_edge]
    rfl
  rw [Relator.power_edge, hq, ← Relator.power_edge]
  exact h' _ hx

end

end
end VC
