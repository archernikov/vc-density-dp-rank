module

public import VCdensity.Graph.Transfer
public import VCdensity.Samples.Lists
public import VCdensity.Selection.Records

/-! # Joint support and empirical classifiers -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## Two successive limits and realization inside the homogeneous extension -/

section
variable {α β : Type} {n : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

namespace Slice
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]

abbrev Space (X : ℕ → Type) := Σ i : ℕ × ℕ, X i.2
variable {U : Ultrafilter (Space X)}

def double (F : Ultrafilter ℕ) := F.bind (fun i => F.map (Prod.mk i))

theorem twice {p : ℕ × ℕ → Prop} :
    (∀ᶠ z in double F, p z) ↔ ∀ᶠ i in F, ∀ᶠ n in F, p (i, n) := Iff.rfl

def Usual (F : Ultrafilter ℕ) (U : Ultrafilter (Space X)) :=
  ∀ E : Space X → Prop, (∀ᶠ z in U, E z) → Positive (D := fun i : ℕ × ℕ => X i.2) (double F) E

theorem Usual.cover (h : Usual F U) :
    ∃ W : Ultrafilter (ℕ × (∀ n, X n)), ∀ E : Space X → Prop,
      (∀ᶠ z in U, E z) ↔ ∀ᶠ u : ℕ × (∀ n, X n) in W, ∀ᶠ n in F, E ⟨(u.1, n), u.2 n⟩ := by
  let I := {E : Space X → Prop // ∀ᶠ z in U, E z}
  have he (s : Finset I) : ∃ u : ℕ × (∀ n, X n), ∀ a ∈ s,
      ∀ᶠ n in F, a.val ⟨(u.1, n), u.2 n⟩ := by
    have h₁ := every_finite (R := fun a : I => a.val) s fun a _ => a.property
    obtain ⟨ε, hε, hh⟩ := h _ h₁
    obtain ⟨i, hi⟩ := (twice.mp hh).exists
    obtain ⟨x, hx⟩ := eventual_choice (X := X) (hi.mono fun n hn => pr_positive (hε.trans_le hn))
    exact ⟨(i, x), fun a ha => hx.mono fun _ hh => hh a ha⟩
  obtain ⟨W, hW⟩ := filter_choice (fun a : I => fun u : ℕ × (∀ n, X n) =>
    ∀ᶠ n in F, a.val ⟨(u.1, n), u.2 n⟩) he
  refine ⟨W, fun E => ⟨fun hE => hW ⟨E, hE⟩, fun hE => ?_⟩⟩
  by_contra he
  obtain ⟨u, hu, hu'⟩ := (hE.and (hW ⟨_, Ultrafilter.eventually_not.mpr he⟩)).exists
  exact Ultrafilter.eventually_not.mp hu' hu

def Figure (P : Port F N Ω) (U : Ultrafilter (Space X))
    (v : ∀ z : Space X, α → N z.1.2) (x : α → Ω) :=
  ∀ {β : Type} (φ : L.Formula (α ⊕ β)) (b : ∀ n, β → N n),
    Test φ x (P.read b) ↔ ∀ᶠ z in U, Test φ (v z) (b z.1.2)

theorem Usual.figure [Countable α] (h : Usual F U) (P : Port F N Ω)
    (v : ∀ z : Space X, α → N z.1.2) : ∃ x, Figure P U v x := by
  obtain ⟨W, hW⟩ := h.cover
  let a := fun u : ℕ × (∀ n, X n) => P.read (fun n => v ⟨(u.1, n), u.2 n⟩)
  obtain ⟨x, hx⟩ := P.M.lim W a ⊥
  refine ⟨x, fun φ b => ?_⟩
  rw [hW]
  exact (hx.test φ (fun i => .inl (P.mem b i))).trans
    (eventually_congr (Eventually.of_forall fun _ => P.test _ _ _))

end Slice

end

/-! ## Marginals of the tuple realizing the selected joint type -/

section
variable {α β γ : Type} {n : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

namespace Slice
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]

variable {U : Ultrafilter (Space X)} {v : ∀ z : Space X, α → N z.1.2} {x : α → Ω}

omit [∀ n, Nonempty (X n)] in
theorem Usual.project (h : Usual F U) (E : ℕ → ℕ → Prop) :
    (∀ᶠ z : Space X in U, E z.1.1 z.1.2) ↔ ∀ᶠ i in F, ∀ᶠ n in F, E i n := by
  have he (Q : ℕ → ℕ → Prop) (hQ : ∀ᶠ z : Space X in U, Q z.1.1 z.1.2) :
      ∀ᶠ i in F, ∀ᶠ n in F, Q i n := by
    obtain ⟨c, hc, hh⟩ := h _ hQ
    apply (twice.mp hh).mono
    intro i hi
    filter_upwards [hi] with n hn
    exact (pr_positive (hc.trans_le hn)).choose_spec
  refine ⟨he _, fun hE => ?_⟩
  by_contra! hn
  obtain ⟨i, hi, h'⟩ := (hE.and (he (fun i n => ¬ E i n) hn)).exists
  exact Ultrafilter.eventually_not.mp h' hi

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem Figure.comp (h : Figure P U v x) (g : β → α) :
    Figure P U (fun z => v z ∘ g) (x ∘ g) := by
  intro γ φ b
  simpa only [Test, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] using
    h (φ.relabel (Sum.map g id)) b

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem Figure.realize (h : Figure P U v x) (φ : L.Formula α) :
    φ.Realize x ↔ ∀ᶠ z : Space X in U, φ.Realize (v z) := by
  simpa only [Test, Formula.realize_relabel, Sum.elim_comp_inl] using
    h (φ.relabel (Sum.inl : α → α ⊕ Fin 0)) (fun _ => Fin.elim0)

omit [∀ n, Nonempty (X n)] in
theorem Figure.fixed (hU : Usual F U) {a : ∀ _ : ℕ, ∀ n, α → N n}
    (h : Figure P U (fun z => a z.1.1 z.1.2) x) :
    LimOver L P.M.dom F (fun i => P.read (a i)) x := by
  apply LimOver.of_params
  intro β φ b hb
  rw [← P.read_put hb, h φ, hU.project (fun i n => Test φ (a i n) (P.put b n))]
  exact eventually_congr (Eventually.of_forall fun i => (P.test _ _ _).symm)

omit [∀ n, Nonempty (X n)] in
theorem Usual.avoid (h : Usual F U) {E : Space X → Prop}
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∀ᶠ n in F,
      pr (fun x : X n => E ⟨(i, n), x⟩) < ε) : ∀ᶠ z : Space X in U, ¬ E z := by
  by_contra! hh
  obtain ⟨ε, hε, h'⟩ := h _ hh
  obtain ⟨i, hi, hi'⟩ := ((twice.mp h').and (he ε hε)).exists
  obtain ⟨n, hn, hn'⟩ := (hi.and hi').exists
  exact hn'.not_ge hn
end Slice

end

/-! ## Record support in the original formula language -/

section
variable {β : Type} {m n d k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

namespace Slice
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]

variable {U : Ultrafilter (Space X)} {v : ∀ z : Space X, Fin m → N z.1.2} {x : Fin m → Ω}

def response (v : ∀ z : Space X, Fin m → N z.1.2) (φ : L.Formula (Fin m ⊕ β))
    (z : Space X) (b : ∀ n, β → N n) := Test φ (v z) (b z.1.2)

def Solid (F : Ultrafilter ℕ) (U : Ultrafilter (Space X))
    (v : ∀ z : Space X, Fin m → N z.1.2) :=
  ∀ {k} (φ : L.Formula (Fin m ⊕ Fin k)), ∃ δ, Selects (double F) U (response v φ) δ

omit [∀ n, Nonempty (X n)] in
theorem Solid.usual (h : Solid F U v) : Usual F U := by
  obtain ⟨_, hs⟩ := h (⊥ : L.Formula (Fin m ⊕ Fin 0))
  exact fun _ => hs.positive

omit [∀ (n : ℕ), Nonempty (X n)] in
theorem Solid.support (h : Solid F U v) (hx : Figure P U v x) {E : Space X → Prop}
    (he : ∀ᶠ z in U, E z) (φ : L.Formula (Fin m ⊕ β)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : ℕ) (b : Fin t → ∀ n, β → N n),
      ∀ᶠ i in F, ∀ᶠ n in F, c ≤ pr (fun y : X n => E ⟨(i, n), y⟩ ∧
        ∀ j, Test φ (v ⟨(i, n), y⟩) (b j n) ↔ Test φ x (P.read (b j))) := by
  obtain ⟨d, g, ψ, hψ⟩ := test_left_fin φ
  obtain ⟨δ, hs⟩ := h ψ
  obtain ⟨c, hc, hh⟩ := hs.support he
  refine ⟨c, hc, fun t b => ?_⟩
  let b' := fun (i : Fin t) n => b i n ∘ g
  have dec (i : Fin t) :
      decision U (response v ψ) (b' i) ↔ Test φ x (P.read (b i)) := by
    rw [hψ, show P.read (b i) ∘ g = P.read (b' i) from rfl]
    exact (hx ψ (b' i)).symm
  filter_upwards [twice.mp (hh (univ.image b'))] with i hi
  filter_upwards [hi] with n hn
  refine hn.trans (pr_split fun y hy => ⟨hy.1, fun j => ?_⟩)
  rw [hψ]
  exact (hy.2 (b' j) (mem_image_of_mem _ (mem_univ _))).trans (dec j)

theorem solid [Countable L.Symbols] (F : Ultrafilter ℕ) (v : ∀ z : Space X, Fin m → N z.1.2)
    (h : ∀ {k} (φ : L.Formula (Fin m ⊕ Fin k)) (c : ℝ), 0 < c →
      ∃ δ : ℝ, 0 < δ ∧ Cuts (double F) (response v φ) δ c) :
    ∃ U, Solid F U v := by
  let B (q : Question L m) := response v q.2
  obtain ⟨U, hU⟩ := select (w := double F) B (fun q => h q.2)
  exact ⟨U, fun {k} φ => hU ⟨k, φ⟩⟩

end Slice

end

/-! ## A single positive threshold represents each record -/

section
variable {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

namespace Slice
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]

variable {U : Ultrafilter (Space X)} {v : ∀ z : Space X, Fin m → N z.1.2} {x : Fin m → Ω}

def pattern (p : Fin d → Prop) (r : Fin (d+1) → Prop) :=
  (∀ j, r j.succ ↔ p j) ∧ r 0

def bitTest (φ : L.Formula (Fin m ⊕ Fin k)) (a : Fin m → Ω) (b : Fin k → Ω)
    (c : Fin d → Fin k → Ω) (j : Fin (d+1)) := Test φ a ((Fin.cons b c : Fin (d+1) → Fin k → Ω) j)

theorem pattern_test (φ : L.Formula (Fin m ⊕ Fin k)) (a : Fin m → Ω) (b : Fin k → Ω)
    (c : Fin d → Fin k → Ω) (p : Fin d → Prop) :
    pattern p (bitTest φ a b c) ↔ (∀ j, Test φ a (c j) ↔ p j) ∧ Test φ a b := by
  simp [pattern, bitTest]

omit [∀ (n : ℕ), Nonempty (X n)] in
theorem Solid.threshold (hs : Solid F U v) (hx : Figure P U v x)
    (φ : L.Formula (Fin m ⊕ Fin k)) :
    ∃ (ε : ℝ) (d : ℕ) (c : Fin d → ∀ n, Fin k → N n) (p : Fin d → Prop), 0 < ε ∧
      ∀ b : ∀ n, Fin k → N n, ∀ᶠ i in F, ∀ᶠ n in F,
      let t := pr (fun y : X n => pattern p (bitTest φ (v ⟨(i, n), y⟩) (b n) (fun j => c j n)))
      (Test φ x (P.read b) → 4*ε ≤ t) ∧ (¬Test φ x (P.read b) → t < ε) := by
  obtain ⟨δ, hδ⟩ := hs φ
  obtain ⟨ε, s, hε, h⟩ := hδ.margin
  let c := fun i => (s.equivFin.symm i).val
  let p := decision U (response v φ)
  refine ⟨ε, s.card, c, p ∘ c, hε, fun b => ?_⟩
  have he (z : Space X) : pattern (p ∘ c)
      (bitTest φ (v z) (b z.1.2) (fun j => c j z.1.2)) ↔
      Match (response v φ) p s z ∧ response v φ z b := by
    rw [pattern_test]
    apply and_congr_left
    intro _
    constructor
    · intro ha y hy
      obtain ⟨i, hi⟩ := s.equivFin.symm.surjective ⟨y, hy⟩
      have he : c i = y := congrArg Subtype.val hi
      rw [← he]
      exact ha i
    exact fun hh i => hh _ (s.equivFin.symm i).property
  filter_upwards [twice.mp (h b)] with i hi
  filter_upwards [hi] with n hn
  have hb : Test φ x (P.read b) ↔ p b := hx φ b
  refine ⟨fun ht => hn.1.trans (pr_split fun y hy => (he ⟨(i, n), y⟩).mpr
    ⟨hy.1, hy.2.mpr (hb.mp ht)⟩), fun ht => ?_⟩
  refine lt_of_le_of_lt (pr_split ?_) hn.2
  intro y hy
  obtain ⟨h₁, h₂⟩ := (he ⟨(i, n), y⟩).mp hy
  exact ⟨h₁, fun h' => ht (hb.mpr (h'.mp h₂))⟩
end Slice

end

/-! ## Coding the empirical decision by one formula -/

section
variable {α β : Type} {m n d k : ℕ}

variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

namespace Slice

noncomputable def classifier (φ : L.Formula (Fin m ⊕ Fin k)) (g : Fin n → Fin m → α)
    (h : Fin k → β) (p : Fin d → Prop) (ε : ℝ) : L.Formula (α ⊕ (β ⊕ Fin d × Fin k)) :=
  let a : Fin (d+1) → Fin k → β ⊕ Fin d × Fin k :=
    Fin.cons (Sum.inl ∘ h) (fun j => Sum.inr ∘ Prod.mk j)
  table (fun i : Fin n × Fin (d+1) => φ.relabel (Sum.map (g i.1) (a i.2)))
    (fun t => 2*ε < pr (fun i => pattern p (fun j => t (i, j))))

theorem test_classifier (φ : L.Formula (Fin m ⊕ Fin k)) (g : Fin n → Fin m → α)
    (h : Fin k → β) (p : Fin d → Prop) (ε : ℝ) (x : α → Ω)
    (b : β → Ω) (c : Fin d → Fin k → Ω) :
    Test (classifier φ g h p ε) x (Sum.elim b (Function.uncurry c)) ↔
      2*ε < pr (fun i => pattern p (bitTest φ (x ∘ g i) (b ∘ h) c)) := by
  let a : Fin (d+1) → Fin k → β ⊕ Fin d × Fin k :=
    Fin.cons (Sum.inl ∘ h) (fun j => Sum.inr ∘ Prod.mk j)
  have he (i j) : Test (φ.relabel (Sum.map (g i) (a j))) x
      (Sum.elim b (Function.uncurry c)) ↔ bitTest φ (x ∘ g i) (b ∘ h) c j := by
    cases j using Fin.cases <;>
      simp [a, bitTest, Test, Sum.elim_comp_map] <;> rfl
  have eq : (fun z : Fin n × Fin (d+1) =>
      Test (φ.relabel (Sum.map (g z.1) (a z.2))) x (Sum.elim b (Function.uncurry c))) =
      fun z => bitTest φ (x ∘ g z.1) (b ∘ h) c z.2 :=
    funext fun _ => propext (he _ _)
  rw [Test, classifier, realize_table]
  exact iff_of_eq (congrArg (fun t : Fin n × Fin (d+1) → Prop =>
    2*ε < pr (fun i => pattern p (fun j => t (i, j)))) eq)
end Slice

end

/-! ## The empirical threshold test on the displayed approximation lists -/

section
variable {α β : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {N : ℕ → T.ModelType.{0, 0, 0}}

namespace Slice
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]

variable {v : ∀ z : Space X, Fin m → N z.1.2}

variable {p : Set (L.Formula (Fin m))} {A : Album T p} {W : ∀ (_ : ℕ) (n), X n → Obj p (N n)}
    {I : ∀ (_ : ℕ) (n), α → N n}

def draw (W : ∀ (_ : ℕ) (n), X n → Obj p (N n)) (z : Space X) :=
  (W z.1.1 z.1.2 z.2).val

def Shows (A : Album T p) (W : ∀ (_ : ℕ) (n), X n → Obj p (N n))
    (I : ∀ (_ : ℕ) (n), α → N n) :=
  ∃ g : A.Page → Fin m → α, ∀ i n z, I i n ∘ g z = (W i n (A.pick z (W i n))).val

theorem classify {M : T.ModelType.{0, 0, 0}} {Y : Type} [Fintype Y] [Nonempty Y]
    (φ : L.Formula (Fin m ⊕ Fin k)) (h : Fin k → β) (r : Fin d → Prop)
    (w : Y → Obj p M) (z : α → M) (g : A.Page → Fin m → α)
    (hg : ∀ i, z ∘ g i = (w (A.pick i w)).val)
    (b : β → M) (c : Fin d → Fin k → M) {e : ℕ} {ε : ℝ}
    (hε : 1 / ((e:ℝ)+1) ≤ ε)
    {v : Prop} (hy : v → 4*ε ≤ pr (fun y => pattern r (bitTest φ (w y).val (b ∘ h) c)))
    (hn : ¬v → pr (fun y => pattern r (bitTest φ (w y).val (b ∘ h) c)) < ε) :
    Test (classifier φ (g ∘ A.page φ (d+1) e) h r ε) z (Sum.elim b (Function.uncurry c)) ↔ v := by
  let B : Fin (d+1) → Fin k → M := Fin.cons (b ∘ h) c
  have he := A.bound φ (d+1) e w B (pattern r)
  rw [test_classifier]
  simp only [Function.comp_apply, hg]
  change (2*ε < pr (fun i => pattern r (answers φ B (w (A.list φ (d+1) e w i))))) ↔ v
  change v → 4*ε ≤ pr (fun y => pattern r (answers φ B (w y))) at hy
  change ¬v → pr (fun y => pattern r (answers φ B (w y))) < ε at hn
  have hp : 0 < ε := lt_of_lt_of_le (by positivity) hε
  obtain ⟨hl, hu⟩ := abs_le.mp he
  exact ⟨fun h' => by by_contra he; linarith [hn he], fun h' => by linarith [hy h']⟩
end Slice

end

end
end VC
