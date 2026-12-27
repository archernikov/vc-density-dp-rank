module

public import VCdensity.Graph.Conclusion
public import VCdensity.Selection.Array
public import VCdensity.Selection.Prediction

/-! # Enforcing the small-cell estimates on the chosen rows -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## Displaying the parameter rows and the approximation lists together -/

section
variable {ι : Type} {m n d r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {l s : ℕ}
    {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g : ℕ}

variable [Fintype ι] {Ω : Type} [L.Structure Ω] {F : Ultrafilter ℕ}
namespace Samples
variable {S : Samples T p ψ θ ι}

open ArrayChoice Slice
variable {P : Port F S.N Ω} {A : Album T p} {x : Stream s}

abbrev Board (θ : Fin s → Scheme L m) (A : Album T p) := Index θ ⊕ (A.Page × Fin m)

def row (S : Samples T p ψ θ ι) (n : ℕ) (q : Choice s (n+1)) (j : Index θ) : S.N n :=
  points Subtype.val ((S.D n).R j.1 (q j.1)) j.2

def panel (S : Samples T p ψ θ ι) (A : Album T p) (n : ℕ) (q : Choice s (n+1)) :
    Board θ A → S.N n :=
  Sum.elim (S.row n q) (points Subtype.val (fun z => (S.S n).w q (A.pick z ((S.S n).w q))))

def data (S : Samples T p ψ θ ι) (x : Stream s) (i n : ℕ) := (S.S n).w (diag (x n) i)

def showAt (S : Samples T p ψ θ ι) (A : Album T p) (x : Stream s) (i n : ℕ) :=
  S.panel A n (diag (x n) i)

theorem exhibits (S : Samples T p ψ θ ι) (A : Album T p) (x : Stream s) :
    Shows A (S.data x) (S.showAt A x) :=
  ⟨fun z j => Sum.inr (z, j), fun _ _ _ => rfl⟩

noncomputable abbrev line (P : Port F S.N Ω) (A : Album T p) (x : Stream s) :=
  ArrayChoice.read P (S.panel A) x

theorem line_inside [Countable L.Symbols] (P : Port F S.N Ω) (A : Album T p) (x : Stream s) :
    P.M.In (arr (line P A x)) := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact P.mem (S.showAt A x i) j

theorem line_mobile {a : Pack Ω} (h : Mobile P (S.panel A) a x) :
    Movable L a (line P A x) :=
  fun g hg => h (fun _ => g) (fun _ => hg)

theorem line_tame [Countable L.Symbols] [Ω ⊨ T] (hr : ¬Depth T p (r+1))
    (P : Port F S.N Ω) (A : Album T p) (x : Stream s) (i : ℕ) :
    Tame L (Pack.of (line P A x i)) := by
  have ht (z : ∀ n, Obj p (S.N n)) (j : Fin m) :
      ∃ d, Low L d (Pack.one (P.read (fun n => (z n).val) j)) :=
    ((P.on_type (p := p) (x := fun n => (z n).val) (fun n => (z n).property)).low hr).tame _
      ⟨j, rfl⟩
  rintro _ ⟨a, rfl⟩
  rcases a with ⟨j, l, b⟩|⟨l, b⟩
  · exact ht (fun n => (S.D n).R j (x n j i) l) b
  exact ht (fun n => S.data x i n (A.pick l (S.data x i n))) b

end Samples

end

/-! ## Rare cells are detected by the same finite lists -/

section
variable {α β γ : Type} {m k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {e t : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

theorem rare_slack [Fintype α] [Fintype β] (f : α → γ) (g : β → γ)
    {δ δ' ε : ℝ} (hd : δ + ε ≤ δ')
    (he : ∀ Q : γ → Prop, |pr (fun x => Q (f x)) - pr (fun y => Q (g y))| ≤ ε) :
    pr (Rare f δ) ≤ pr (Rare g δ') + ε := by
  let Q := fun z => pr (fun x => f x = z) ≤ δ
  have h : pr (fun y => Q (g y)) ≤ pr (Rare g δ') := by
    apply pr_split
    intro y hy
    change pr (fun x => f x = g y) ≤ δ at hy
    unfold Rare
    linarith [(abs_le.mp (he (fun z => z = g y))).1]
  exact (sub_le_iff_le_add'.mp (abs_le.mp (he Q)).2).trans (add_le_add h le_rfl)

namespace Album
variable (A : Album T p) (φ : L.Formula (Fin m ⊕ Fin k)) (t e : ℕ) {N : T.ModelType.{0, 0, 0}}
    {X : Type} [Fintype X] [Nonempty X]

def mark (δ c : ℝ) (w : X → Obj p N) (b : Fin t → Fin k → N) :=
  c ≤ pr (Rare (answers φ b ∘ w ∘ A.list φ t e w) δ)

theorem compare_marks {δ c : ℝ} (hd : 1/((e:ℝ)+1) ≤ δ/4) (hc : 1/((e:ℝ)+1) ≤ c/4)
    (w : X → Obj p N) (b : Fin t → Fin k → N) :
    (c ≤ pr (Rare (answers φ b ∘ w) (δ/2)) → A.mark φ t e (3*δ/4) (3*c/4) w b) ∧
    (A.mark φ t e (3*δ/4) (3*c/4) w b → c/2 ≤ pr (Rare (answers φ b ∘ w) δ)) := by
  let f := answers φ b ∘ w
  let g := f ∘ A.list φ t e w
  have h (Q : (Fin t → Prop) → Prop) : |pr (fun i => Q (g i)) - pr (fun x => Q (f x))| ≤ 1/((e:ℝ)+1) :=
    A.bound φ t e w b Q
  have h' (Q : (Fin t → Prop) → Prop) : |pr (fun x => Q (f x)) - pr (fun i => Q (g i))| ≤ 1/((e:ℝ)+1) :=
    by rw [abs_sub_comm]; exact h Q
  change (c ≤ pr (Rare f (δ/2)) → 3*c/4 ≤ pr (Rare g (3*δ/4))) ∧
    (3*c/4 ≤ pr (Rare g (3*δ/4)) → c/2 ≤ pr (Rare f δ))
  constructor
  · intro h₁
    linarith [rare_slack f g (δ := δ/2) (δ' := 3*δ/4) (by linarith) h']
  intro h₂
  linarith [rare_slack g f (δ := 3*δ/4) (δ' := δ) (by linarith) h]
end Album

end

/-! ## Bounding simultaneous failures of small-cell estimates -/

section
variable {ι : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {e t s : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

namespace Album
variable (A : Album T p)

theorem mark_charts (hr : ¬Depth T p r) (φ : L.Formula (Fin m ⊕ Fin k))
    (t e : ℕ) (δ c : ℝ) :
    ∃ d, ∀ (N : T.ModelType.{0, 0, 0}) {X Q : Type}
      [Fintype X] [Nonempty X] (w : Q → X → Obj p N),
      Charts (fun q => A.mark φ t e δ c (w q)) d := by
  obtain ⟨d, _, hd⟩ := cutoffs hr φ
  let I := Fin (A.length φ t e) × Fin t
  let test := fun h : I → Prop => c ≤ pr (Rare (fun i j => h (i, j)) δ)
  refine ⟨tableDegree I d, fun N X Q _ _ w => ?_⟩
  let R := fun (a : I) (q : Q) y => Holds φ (w q (A.list φ t e (w q) a.1)).val y
  have hc : ∀ a, Charts (R a) d :=
    fun a => (hd N).1.charts.pull (fun q => w q (A.list φ t e (w q) a.1)) id
  exact (table_charts hc).pull id (fun b : Fin t → Fin k → N => (fun a => b a.2, test))
end Album
variable {ψ : Scheme L m} {θ : Fin s → Scheme L m}
variable [Fintype ι]
namespace Samples
variable {S : Samples T p ψ θ ι}

def excess (S : Samples T p ψ θ ι) (φ : L.Formula (Fin m ⊕ Fin k)) (t : ℕ) (δ c : ℝ)
    (n : ℕ) (q : Choice s (n+1)) (b : Fin t → Fin k → (S.D n).N) :=
  (S.S n).toSurvey.small φ b δ c q

theorem disperse (S : Samples T p ψ θ ι) (hr : ¬Depth T p r)
    (φ : L.Formula (Fin m ⊕ Fin k)) {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℕ, ∃ d : ℕ,
      Unlikely (fun n => Draws.AllHit (ι := Fin d) (S.excess φ t δ c n)) := by
  obtain ⟨A⟩ := album hr
  obtain ⟨δ, hd, hs⟩ := S.small φ (half_pos hc)
  refine ⟨δ/2, half_pos hd, fun t => ?_⟩
  obtain ⟨e, he⟩ := exists_nat_one_div_lt (show 0 < min (δ/4) (c/4) by positivity)
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp he.le
  obtain ⟨d, hch⟩ := A.mark_charts hr φ t e (3*δ/4) (3*c/4)
  let R := fun (n : ℕ) (q : Choice s (n+1)) =>
    A.mark φ t e (3*δ/4) (3*c/4) ((S.S n).w q)
  have hv (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, ∀ b, pr (fun q => R n q b) < η := by
    filter_upwards [hs t η hη] with n hn
    intro b
    exact lt_of_le_of_lt (pr_split (fun q => (A.compare_marks φ t e h₁ h₂ _ b).2)) (hn b)
  refine ⟨d+1, (Unlikely.overlap (R := R) (fun n => hch _ _) hv).mono ?_⟩
  rintro n q ⟨b, hb⟩
  exact ⟨b, fun i => (A.compare_marks φ t e h₁ h₂ _ b).1 (hb i)⟩
end Samples

end

/-! ## Choosing the rows so every record satisfies the rare-cell estimates -/

section
variable {α β γ ι : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {e l t s : ℕ}
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g : ℕ}

variable [Fintype ι] {Ω : Type} [L.Structure Ω] {F : Ultrafilter ℕ}
namespace Samples
variable {S : Samples T p ψ θ ι}

open ArrayChoice Slice
variable {P : Port F S.N Ω} {A : Album T p} {x : Stream s} {u : ι × Piece ψ ≃ Fin k}
    {U : Ultrafilter (Space S.V)}

abbrev Request (L : Language.{0, 0}) (m : ℕ) := Question L m × ℕ × ℕ

def reject (S : Samples T p ψ θ ι) (δ : Question L m → ℕ → ℝ)
    (d : Request L m → ℕ) (i : Request L m) (n : ℕ) :=
  Draws.AllHit (ι := Fin (d i))
    (S.excess i.1.2 i.2.2 (δ i.1 i.2.1) (1/((i.2.1:ℝ)+1)) n)

theorem requests (S : Samples T p ψ θ ι) (hr : ¬Depth T p r) :
    ∃ (δ : Question L m → ℕ → ℝ) (d : Request L m → ℕ),
      (∀ q i, 0 < δ q i) ∧ ∀ i, Unlikely (S.reject δ d i) := by
  choose δ hd h using fun (q : Question L m) (i : ℕ) =>
    S.disperse hr q.2 (show (0:ℝ) < 1/((i:ℝ)+1) by positivity)
  choose d he using fun i : Request L m => h i.1 i.2.1 i.2.2
  exact ⟨δ, d, hd, he⟩

theorem rare_congr [Fintype α] {f : α → β} {g : α → γ} (δ : ℝ)
    (he : ∀ x y, f x = f y ↔ g x = g y) : Rare f δ = Rare g δ := by
  funext x
  unfold Rare
  simp only [he]

theorem cuts {δ : Question L m → ℕ → ℝ} {d : Request L m → ℕ}
    (hf : F.toFilter ≤ atTop) (hs : Skips x F d (S.reject δ d))
    (hp : ∀ q i, 0 < δ q i) (φ : L.Formula (Fin m ⊕ Fin k)) (c : ℝ) (hc : 0 < c) :
    ∃ a, 0 < a ∧ Cuts (double F) (response (draw (S.data x)) φ) a c := by
  obtain ⟨e, he⟩ := exists_nat_one_div_lt hc
  let q : Question L m := ⟨k, φ⟩
  let a := δ q e
  refine ⟨a, hp _ _, fun t => ?_⟩
  let b := fun n j => (t.equivFin.symm j).val n
  let j : Request L m := (q, e, t.card)
  have h := hs.eventual hf j
    (fun n z => S.excess φ t.card a (1/((e:ℝ)+1)) n z (b n))
    (fun n y hy => ⟨b n, hy⟩)
  apply twice.mpr
  filter_upwards [h] with i hi
  filter_upwards [hi] with n hn
  let f := fun y : S.V n => fun k : ↥t => response (draw (S.data x)) φ ⟨(i, n), y⟩ k.val
  have eq : Rare f a = Rare (answers φ (b n) ∘ S.data x i n) a := by
    apply rare_congr
    intro y z
    exact ⟨fun hh => funext fun l => congrFun hh (t.equivFin.symm l), fun hh =>
      funext fun l => by
        obtain ⟨u, rfl⟩ := t.equivFin.symm.surjective l
        exact congrFun hh u⟩
  change pr (Rare f a) ≤ c
  rw [eq]
  exact (lt_of_not_ge hn).le.trans he.le

theorem prepare [Countable L.Symbols] (hr : ¬Depth T p r) (A : Album T p)
    {D : Pack Ω} (hD : P.M.In D) :
    ∃ (x : Stream s) (U : Ultrafilter (Space S.V)),
      ArrayChoice.Separated x F ∧ Mobile P (S.panel A) D x ∧ Solid F U (draw (S.data x)) := by
  obtain ⟨δ, d, hδ, hd⟩ := S.requests hr
  obtain ⟨x, hx, hm, hs⟩ := mobile hD (S.panel A) hd
  obtain ⟨U, hU⟩ := solid F (draw (S.data x)) (fun {_} => cuts P.hf hs hδ)
  exact ⟨_, _, hx, hm, hU⟩
end Samples

end

end
end VC
