module

public import VCdensity.Graph.Scales

/-! # A criterion for paths at every required scale -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## A maximal disjoint family of balls and its representatives -/

section
variable {α β : Type} {m : ℕ}

open Real
variable [Fintype α] {W V : Finset α} {D : β → β → Prop} {Z : α → β} {u : ℝ} {x y : α}

omit [Fintype α] in
theorem disjoint_centers (V : Finset α) (B : α → Finset α) (hB : ∀ x ∈ V, x ∈ B x) :
    ∃ t ⊆ V, (t : Set α).PairwiseDisjoint B ∧
      ∀ x ∈ V, ∃ y ∈ t, ∃ z, z ∈ B x ∧ z ∈ B y := by
  let S := V.powerset.filter fun t : Finset α => (t : Set α).PairwiseDisjoint B
  have hn : S.Nonempty := ⟨∅, by simp [S]⟩
  obtain ⟨t, ht, hm⟩ := exists_max_image S Finset.card hn
  obtain ⟨ht, hp⟩ := mem_filter.mp ht
  have hh := mem_powerset.mp ht
  refine ⟨t, hh, hp, ?_⟩
  intro x hx
  by_contra! hb
  have hxt : x ∉ t := fun h => hb _ h _ (hB _ hx) (hB _ hx)
  have hd (y) (hy : y ∈ t) : Disjoint (B x) (B y) :=
    disjoint_left.mpr (fun _ h => hb _ hy _ h)
  have he : insert x t ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hh), ?_⟩
    intro a ha b hb hab
    change Disjoint (B a) (B b)
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact (hab rfl).elim
    · exact hd _ hb'
    · exact (hd _ ha').symm
    exact hp ha' hb' hab
  have hc := hm _ he
  rw [card_insert_of_notMem hxt] at hc
  omega

theorem mass_disjoint (B : α → Finset α) (ht : (V : Set α).PairwiseDisjoint B) :
    (∑ x ∈ V, mass (B x)) ≤ 1 := by
  apply le_trans _ (mass_le (V.biUnion B))
  simp only [mass_eq, ← sum_div, ← Nat.cast_sum, card_biUnion ht, le_refl]

structure Representatives (D : β → β → Prop) (Z : α → β) (V : Finset α)
    (m : ℕ) (u : ℝ) (A : α → α) : Prop where
  inside : ∀ x ∈ V, A x ∈ V
  dist : ∀ x ∈ V, Route D (2*(m+1)) (Z x) (Z (A x))
  size : ((vals V A).card:ℝ) ≤ exp u

theorem Sandwich.net (h : Sandwich D Z W V m u) (hg : Graph D) (hv : V ⊆ W) :
    ∃ A, Representatives D Z V m u A := by
  let B := nbhd D Z W (m+1)
  obtain ⟨t, ht, hd, he⟩ := disjoint_centers V B (fun x hx =>
    mem_nbhd.mpr ⟨hv hx, hg.stays _ _⟩)
  have he' (x : α) : ∃ y, x ∈ V → y ∈ t ∧ Route D (2*(m+1)) (Z x) (Z y) := by
    by_cases hx : x ∈ V
    · obtain ⟨y, hy, z, hz, hz'⟩ := he x hx
      rw [two_mul]
      exact ⟨y, fun _ => ⟨hy, (mem_nbhd.mp hz).2.add ((mem_nbhd.mp hz').2.rev hg)⟩⟩
    exact ⟨x, fun h => (hx h).elim⟩
  choose A hA using he'
  refine ⟨A, fun x hx => ht (hA x hx).1, fun x hx => (hA x hx).2, ?_⟩
  have hs : vals V A ⊆ t := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_vals.mp hy
    exact (hA x hx).1
  apply (Nat.cast_le.mpr (card_le_card hs) : ((vals V A).card:ℝ) ≤ _).trans
  have hh := (sum_le_sum (s := t) (fun x hx => (h _ (ht hx)).2)).trans (mass_disjoint B hd)
  rw [sum_const, nsmul_eq_mul, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at hh
  exact hh

end

/-! ## Restricting the estimates to a large set of vertices -/

section
variable {α β ι : Type}

open Real
variable [Fintype α] {W V U : Finset α} {D : β → β → Prop} {Z : α → β} {p q C : ℝ} {x y : α}

variable [Nonempty α] [Fintype ι] [Nonempty ι] {σ : ι → Type} {f : (i : ι) → α → σ i} {h : ℝ}
    {A : α → α}

structure Exponents (p q C : ℝ) : Prop where
  hp : 1/2 < p
  hp' : p < 1
  hq : 0 < q
  hq' : q < p
  hC : 1 ≤ C

theorem Exponents.pos (H : Exponents p q C) : 0 < p := H.hq.trans H.hq'
theorem Exponents.gap (H : Exponents p q C) : 0 < q/p := div_pos H.hq H.pos
theorem Exponents.decay (H : Exponents p q C) : q/p < 1 := (div_lt_one H.pos).mpr H.hq'
theorem Exponents.const (H : Exponents p q C) : 0 < C := zero_lt_one.trans_le H.hC

theorem Spread.inside (H : Exponents p q C) (hs : Spread p q C f)
    (hw : Colored f D Z W) (hu : U ⊆ W)
    (hh : 0 ≤ h) (hum : exp (-h) ≤ mass U) :
    ∃ T ⊆ U, T.Nonempty ∧ 1 ≤ 2*exp h * mass T ∧ ∃ R : List (Tag ↥T),
      R.length = Fintype.card ι ∧ Within (fun x y => D (Z x.val) (Z y.val)) R ∧
      Improves univ R p q (restrictedC (Fintype.card ι) C h) := by
  obtain ⟨R, hR, he, hi⟩ := hs
  let K := cutoff (Fintype.card ι) h
  have hk := zero_lt_one.trans_le (cutoff_ge (Fintype.card_pos (α := ι)) hh)
  have ht : 2 * R.length * (univ : Finset α).card * (Fintype.card Unit:ℝ) ≤ K * U.card := by
    have hn := scale_mass hum
    rw [mass_eq, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), one_mul] at hn
    rw [hR, card_univ, Fintype.card_unit, Nat.cast_one, mul_one]
    unfold K cutoff
    rw [mul_assoc _ (exp h)]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  let χ (_ : α) := ()
  obtain ⟨T, hT, hT', hTh⟩ := prune hk ht χ
  have hnon : T.Nonempty := by
    have h₀ := card_pos.mpr (mass_pos.mp ((exp_pos _).trans_le hum))
    exact card_pos.mp (by omega)
  have hi' := (hi.trim hTh (subset_univ _) hk.le H.const.le H.hq'.le).subtype
  rw [hR] at hi'
  refine ⟨T, hT, hnon, scale_half hum (mass_half hT'), _, by simpa using hR, ?_, hi'⟩
  intro A hA x y heq
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hA
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hE
  obtain ⟨i, hf⟩ := he P hP
  exact hw _ (hu (hT x.property)) _ (hu (hT y.property)) i (hf (by simpa [rebase, χ] using heq))

omit [Fintype α] [Nonempty α] in
theorem reps_subtype {T : Finset α} (h : T ⊆ V) (A : α → α) :
    (vals univ (fun x : ↥T => A x.val)).card ≤ (vals V A).card := by
  apply card_le_card
  intro z hz
  obtain ⟨x, _, rfl⟩ := mem_vals.mp hz
  exact val_mem _ (h x.property)

end

/-! ## Sizes of the definable balls used as tests -/

section
variable {α β : Type} {m k r : ℕ}

open Real
variable [Fintype α] {V : Finset α} {D : β → β → Prop} {Z : α → β} {u : ℝ} {x y : α}

def stride (o : ℕ) := 4*(o+1)
def sight (o m r k : ℕ) := 2*(m+1) + stride o*(r+k)
def radius (r k i : ℕ) := (16*(1+r+k))^i

theorem stride_pos (o : ℕ) : 0 < stride o := by unfold stride; omega

theorem radius_pos (r k i : ℕ) : 0 < radius r k i := by unfold radius; positivity

theorem radius_incr (r k : ℕ) : StrictMono (radius r k) :=
  pow_right_strictMono₀ (by omega : 1 < 16*(1+r+k))

theorem sight_le {o i : ℕ} (ho : o ≤ radius r k i) :
    let m := radius r k i
    2*(m+1) + sight o m r k + sight o m r k + 2*(m+1) ≤ radius r k (i+1) := by
  have hp := radius_pos r k i
  let m := radius r k i
  have hh : stride o ≤ 8*m := by unfold stride m; omega
  have he : radius r k (i+1) = m * (16*(1+r+k)) := pow_succ _ _
  rw [he]
  unfold sight
  change 2*(m+1) + (2*(m+1) + _) + (2*(m+1)+_) + 2*(m+1) ≤ _
  have hm : 1 ≤ m := hp
  nlinarith only [hm, Nat.mul_le_mul_right (r+k) hh]

omit [Fintype α] in
theorem Representatives.step {o : ℕ} {A : α → α} (h : Representatives D Z V o u A)
    (hg : Graph D) (hx : x ∈ V) (hy : y ∈ V) (he : A x = A y) :
    Route D (stride o) (Z x) (Z y) := by
  have he' := h.dist x hx
  rw [he] at he'
  rw [show stride o = 2*(o+1)+2*(o+1) by unfold stride; omega]
  exact he'.add ((h.dist y hy).rev hg)

omit [Fintype α] in
theorem Representatives.separate {o i : ℕ} {A : α → α}
    (h : Representatives D Z V (radius r k i) u A)
    (ho : o ≤ radius r k i) (hg : Graph D) (hx : x ∈ V) (hy : y ∈ V)
    (he : ¬Route D (radius r k (i+1)) (Z x) (Z y))
    {z : β} (ha : Route D (sight o (radius r k i) r k) (Z (A x)) z)
    (hb : Route D (sight o (radius r k i) r k) (Z (A y)) z) : False :=
  he (((((h.dist x hx).add ha).add (hb.rev hg)).add ((h.dist y hy).rev hg)).mono hg (sight_le ho))

omit [Fintype α] in
theorem Representatives.contains {o : ℕ} {A : α → α} (h : Representatives D Z V m u A)
    (hg : Graph D) (hx : x ∈ V) {y z : β}
    (hy : Route (Route D (stride o)) k (Z x) y)
    (hz : Route (Route D (stride o)) r y z) :
    Route D (sight o m r k) (Z (A x)) z := by
  have he := (hy.add hz).expand
  rw [Nat.add_comm k r] at he
  exact ((h.dist x hx).rev hg).add he

end

/-! ## Separated walks on an arbitrary large internal subset -/

section
variable {α β ι : Type} {m n k : ℕ}

open Real
variable [Fintype α] {W V U : Finset α} {D : β → β → Prop} {Z : α → β} {p q C v : ℝ} {x y : α}

variable [Nonempty α] [Fintype ι] [Nonempty ι] {σ : ι → Type} {f : (i : ι) → α → σ i} {h w s t : ℝ}
    {j l N o : ℕ} {A B : α → α}

theorem Quota.realize (H : Exponents p q C)
    (hc : Quota (Fintype.card ι) k j l N C (q/p) v s t h w)
    (hf : Spread p q C f) (hw : Colored f D Z W) (hg : Graph D)
    (hv : V ⊆ W) (hu : U ⊆ V) (hum : exp (-h) ≤ mass U)
    (ha : Representatives D Z V m s A)
    (hb : Representatives D Z V o t B)
    (he : Sandwich D Z W V n v)
    (hCh : Charts (fun y x => Route D n (Z x) (Z y)) k)
    (F : (Fin N → β) → Finset α) (hF : ∀ e, mass (F e) ≤ exp (-w)) :
    ∃ T ⊆ U, Itinerary
      (fun x y : ↥T => Route D (stride o) (Z x.val) (Z y.val))
      (fun x y => Route D n (Z x.val) (Z y.val))
      (fun x => A x.val) (fun e x => x.val ∈ F (Z ∘ e))
      (warmup (Fintype.card ι) j) (afterSteps (Fintype.card ι) j l) := by
  obtain ⟨T, hT, hn, hm, R, hr, hd, hi⟩ := hf.inside H hw (hu.trans hv) hc.nn hum
  let := hn.to_subtype
  have ht := hT.trans hu
  let Z' (x : ↥T) := Z x.val
  have hw' : Within (fun x y => Route D (stride o) (Z' x) (Z' y)) R :=
    fun P hp x y heq => (Route.one (hd P hp x y heq)).mono hg (stride_pos _)
  have he' (x : ↥T) :
      pr (fun y : ↥T => Route D n (Z' x) (Z' y)) ≤ 1/(2*(resolution v:ℝ)) := by
    apply le_trans _ hc.sections
    apply le_trans _ (scale_loss (h := h) (he _ (ht x.property)).1)
    exact restrict_pr (P := fun y => Route D n (Z' x) (Z y)) (by positivity) hm
      (fun y hy hyy => mem_nbhd.mpr ⟨hv (ht hy), hyy⟩)
  have hF' (e : Fin N → α) :
      pr (fun x : ↥T => x.val ∈ F (Z ∘ e)) ≤ exp (-w/2) := by
    apply le_trans _ hc.tests
    apply le_trans _ (scale_loss (h := h) (hF (Z ∘ e)))
    exact restrict_pr (P := fun y => y ∈ F (Z ∘ e)) (by positivity) hm
      (fun _ _ h => h)
  refine ⟨T, hT, ?_⟩
  have ht' := hc.bound
  rw [← hr]
  apply perform hi H.hp H.hq H.hq' (restrictedC_ge Fintype.card_pos H.hC hc.nn)
    hc.enlarge hw' _ (fun x => B x.val)
    (fun x y h => hb.step hg (ht x.property) (ht y.property) h)
    ((Nat.cast_le.mpr (reps_subtype ht A)).trans ha.size)
    ((Nat.cast_le.mpr (reps_subtype ht B)).trans hb.size)
    (hCh.pull Subtype.val Subtype.val) he' hc.acc hc.res hc.rate_le _ hF' (by rwa [hr])

end

/-! ## The finite walk criterion -/

section
variable {α β ι : Type} {m n k r : ℕ}

open Real
variable [Fintype α] {W V U : Finset α} {D : β → β → Prop} {Z : α → β} {p q C v : ℝ} {x y : α}

variable [Nonempty α] [Fintype ι] [Nonempty ι] {σ : ι → Type} {f : (i : ι) → α → σ i} {h w s t : ℝ}
    {j l N o : ℕ} {A B : α → α}

def Criterion (D X : β → β → Prop) (Z : α → β) (V : Finset α)
    (r k N : ℕ) (h w : ℝ) :=
  ∀ U ⊆ V, exp (-h) ≤ mass U →
    ∀ F : (Fin N → β) → Finset α, (∀ e, mass (F e) ≤ exp (-w)) →
    ∃ (e : Fin N → β) (y : α), (∀ i j, i ≠ j → ∀ z, X (e i) z → ¬X (e j) z) ∧
      ∀ i, ∃ g : ℕ → α, g k = y ∧
        (∀ j ≤ k, g j ∈ U ∧ g j ∉ F e) ∧ (∀ j < k, D (Z (g j)) (Z (g (j+1)))) ∧
        ∀ z, Route D r (Z (g 0)) z → X (e i) z

theorem Quota.criterion {i : ℕ} (H : Exponents p q C)
    (hc : Quota (Fintype.card ι) k j l N C (q/p) v s t h w)
    (hf : Spread p q C f) (hw : Colored f D Z W) (hg : Graph D)
    (hv : V ⊆ W)
    (hm : m = radius r (warmup (Fintype.card ι) j) i)
    (hn : n = radius r (warmup (Fintype.card ι) j) (i+1))
    (ho : o ≤ m)
    (ha : Sandwich D Z W V m s) (hb : Sandwich D Z W V o t)
    (he : Sandwich D Z W V n v)
    (hCh : Charts (fun y x => Route D n (Z x) (Z y)) k) :
    Criterion (Route D (stride o)) (Route D (sight o m r (warmup (Fintype.card ι) j)))
      Z V r (afterSteps (Fintype.card ι) j l) N h w := by
  subst m n
  obtain ⟨A, hA⟩ := ha.net hg hv
  obtain ⟨B, hB⟩ := hb.net hg hv
  intro U hu hum F hF
  obtain ⟨T, hT, e, y, he', hg'⟩ := hc.realize H hf hw hg hv hu hum hA hB he hCh F hF
  have ht := hT.trans hu
  refine ⟨fun i => Z (A (e i).val), y.val, fun i j hij z hz hz' =>
    hA.separate ho hg (ht (e i).property) (ht (e j).property) (he' i j hij) hz hz', ?_⟩
  intro i
  obtain ⟨g, hd, hy, hw', hF'⟩ := hg' i
  refine ⟨fun j => (g j).val, congrArg Subtype.val hy,
    fun j hj => ⟨hT (g j).property, hF' _ hj⟩, hw', fun z hz => ?_⟩
  exact hA.contains hg (ht (e i).property)
    (hd.map (fun x : ↥T => Z x.val) (fun _ _ h => h)) hz

end

/-! ## A schedule of walk tests along an ultrafilter -/

section
variable {α β : Type} {m n k r : ℕ}

open Real
variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {D : ∀ n, Y n → Y n → Prop}
    {Z : ∀ n, X n → Y n} {V W : ∀ n, Finset (X n)} {b j o : ℕ} {u : ℕ → ℕ → ℝ} {F : Ultrafilter ℕ}
    {η : ℝ}

theorem eventual_choice {I : Type} {X : I → Type} [∀ i, Nonempty (X i)] {f : Filter I}
    {P : (i : I) → X i → Prop} (h : ∀ᶠ i in f, ∃ x, P i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in f, P i (x i) := by
  let x i := Classical.epsilon (fun y => P i y)
  exact ⟨x, h.mono fun i hi => Classical.epsilon_spec hi⟩

def Vanishes (F : Ultrafilter ℕ) (D : ∀ n, Y n → Y n → Prop) (Z : ∀ n, X n → Y n)
    (W : ∀ n, Finset (X n)) (m : ℕ) :=
  ∀ c : ℝ, 0 < c → ∀ᶠ n in F.toFilter, ∀ x ∈ W n,
    mass (nbhd (D n) (Z n) (W n) m x) ≤ c

structure Schedule (F : Ultrafilter ℕ) (D : ∀ n, Y n → Y n → Prop) (Z : ∀ n, X n → Y n)
    (W V : ∀ n, Finset (X n)) (b r o : ℕ) (H : ℕ → ℕ → ℝ) : Prop where
  sets : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in F.toFilter, V n ⊆ W n ∧ η ≤ mass (V n)
  grows : ∀ i ≤ b, Tendsto (H i) F.toFilter atTop
  tests : ∀ i < b, ∃ a k : ℕ, ∀ N : ℕ, ∀ᶠ n in F.toFilter,
    Criterion (Route (D n) o) (Route (D n) a) (Z n) (V n) r k N (H (i+1) n) (H i n / 2)

structure LevelsAt (D : β → β → Prop) (Z : α → β) [Fintype α] (W V : Finset α)
    (r k b : ℕ) (η : ℝ) (f : ℕ → ℝ) : Prop where
  good : Graph D
  sub : V ⊆ W
  large : η ≤ mass V
  bounds : ∀ i ≤ bands b, Sandwich D Z W V (radius r k i) (f i)

variable (hs : ∀ᶠ n in F.toFilter, LevelsAt (D n) (Z n) (W n) (V n) r k b η
  (fun i => u i n))

include hs in
omit [∀ (n : ℕ), Nonempty (X n)] in
theorem levels_descend (hη : 0 < η) : Descends F u (bands b) := by
  intro i j hij hj
  rcases hij.eq_or_lt with rfl|h
  · exact Eventually.of_forall fun _ => le_rfl
  filter_upwards [hs] with n hn
  exact (hn.bounds _ (h.le.trans hj)).antitone hn.good (mass_pos.mp
    (hη.trans_le hn.large)) (radius_incr r k h) (hn.bounds _ hj)

include hs in
omit [∀ (n : ℕ), Nonempty (X n)] in
theorem levels_grow (hη : 0 < η) (hv : Vanishes F D Z W (radius r k (bands b)+1)) :
    ∀ i ≤ bands b, Tendsto (u i) F.toFilter atTop := by
  intro i hi
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [hs, hv _ (exp_pos (-c))] with n hn hc
  obtain ⟨x, hx⟩ := mass_pos.mp (hη.trans_le hn.large)
  have h := hc x (hn.sub hx)
  have he := (hn.bounds i hi x hx).2.trans ((mass_mono (nbhd_mono hn.good
    (Nat.succ_le_succ ((radius_incr r k).monotone hi)))).trans h)
  exact neg_le_neg_iff.mp (exp_le_exp.mp he)

end

/-! ## Recovering large sets of uniformly small neighborhoods -/

section
variable {n k : ℕ}

variable {F : Ultrafilter ℕ} {X Y : ℕ → Type} [∀ n, Fintype (X n)] {D : ∀ n, Y n → Y n → Prop}
    {Z : ∀ n, X n → Y n}

def SparseBalls (F : Ultrafilter ℕ) (D : ∀ n, Y n → Y n → Prop) (Z : ∀ n, X n → Y n)
    (l : ℕ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F.toFilter,
    c ≤ pr (fun x => pr (fun y => Route (D n) l (Z n x) (Z n y)) ≤ ε)

theorem SparseBalls.large (hf : F.toFilter ≤ atTop) (h : SparseBalls F D Z k) :
    ∃ (V : ∀ n, Finset (X n)) (c : ℝ), 0 < c ∧
      (∀ᶠ n in F.toFilter, c ≤ mass (V n)) ∧ Vanishes F D Z V k := by
  obtain ⟨c, hc, h⟩ := h
  let f := fun n x => pr (fun y => Route (D n) k (Z n x) (Z n y))
  let R (i n : ℕ) (s : Finset (X n)) := ∀ x ∈ s, f n x ≤ 1/((i:ℝ)+1)
  have he (I : Finset ℕ) : ∀ᶠ n in F.toFilter, ∃ s : Finset (X n),
      c ≤ mass s ∧ ∀ i ∈ I, R i n s := by
    filter_upwards [h (1/((I.sup id:ℕ) + (1:ℝ))) (by positivity)] with n hn
    refine ⟨univ.filter fun x => f n x ≤ 1/((I.sup id:ℕ) + (1:ℝ)), by rwa [mass_event],
      fun i hi x hx => (mem_filter.mp hx).2.trans ?_⟩
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_sup (f := id) hi) 1)
  obtain ⟨V, hV, h'⟩ := diagonal hf (fun _ s => c ≤ mass s) R he
  refine ⟨V, c, hc, hV, fun ε hε => ?_⟩
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  filter_upwards [h' i] with n hn
  intro x hx
  unfold nbhd
  rw [mass_filter]
  exact (pr_split (fun _ h => h.2)).trans ((hn x hx).trans hi.le)

theorem Vanishes.sub {V W : ∀ n, Finset (X n)} (h : Vanishes F D Z V k)
    (hs : ∀ᶠ n in F.toFilter, W n ⊆ V n) : Vanishes F D Z W k := by
  intro c hc
  filter_upwards [hs, h c hc] with n hn h'
  intro x hx
  exact (mass_mono (filter_subset_filter _ hn)).trans (h' x (hn hx))

end

/-! ## From vanishing neighborhoods to separated fans at every level -/

section
variable {α β ι : Type} {m n d k r : ℕ}

open Real
variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {D : ∀ n, Y n → Y n → Prop}
    {Z : ∀ n, X n → Y n} {V W : ∀ n, Finset (X n)} {b j o : ℕ} {u : ℕ → ℕ → ℝ} {t : ℕ → ℕ}
    {F : Ultrafilter ℕ} {p q C η : ℝ}

variable [Fintype ι] [Nonempty ι] {σ : ℕ → ι → Type} {f : ∀ n, (i : ι) → X n → σ n i}

def GraphData {ρ : ι → Type} (p q C : ℝ) (f : (i : ι) → α → ρ i)
    (D : β → β → Prop) (Z : α → β) [Fintype α] (W : Finset α) (c : ℝ) :=
  Spread p q C f ∧ c ≤ mass W ∧ Graph D ∧ Colored f D Z W

def TameBalls (F : Ultrafilter ℕ) (D : ∀ n, Y n → Y n → Prop) (Z : ∀ n, X n → Y n) :=
  ∀ m, ∃ k, ∀ᶠ n in F.toFilter, Charts (fun y x => Route (D n) m (Z n x) (Z n y)) k

theorem simultaneous_levels {c : ℝ} (H : Exponents p q C) (hc : 0 < c)
    (he : ∀ᶠ n in F.toFilter, GraphData p q C (f n) (D n) (Z n) (W n) c) (r k b : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ (V : ∀ n, Finset (X n)) (u : ℕ → ℕ → ℝ),
      ∀ᶠ n in F.toFilter, LevelsAt (D n) (Z n) (W n) (V n) r k b η (fun i => u i n) := by
  obtain ⟨η, hη, hh⟩ := Spread.levels ι H.pos H.hp' H.hq H.hq' H.const hc (radius r k) (bands b+1)
  have ht : ∀ᶠ n in F.toFilter, ∃ g : Finset (X n) × (ℕ → ℝ),
      LevelsAt (D n) (Z n) (W n) g.1 r k b η g.2 := by
    filter_upwards [he] with n hn
    obtain ⟨V, hV, hv, u, hu⟩ := hh hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
    exact ⟨(V, u), hn.2.2.1, hV, hv, fun i hi => hu i (Nat.lt_succ_of_le hi)⟩
  obtain ⟨g, hg⟩ := eventual_choice ht
  exact ⟨η, hη, fun n => (g n).1, fun i n => (g n).2 i, hg⟩

theorem schedule_of_levels {c : ℝ} (H : Exponents p q C)
    (he : ∀ᶠ n in F.toFilter, GraphData p q C (f n) (D n) (Z n) (W n) c)
    (hCh : TameBalls F D Z)
    (hj : ∀ i < b, rate (q/p) j ≤ factor (inflation (Fintype.card ι) (q/p)) i / 128)
    (hη : 0 < η)
    (hs : ∀ᶠ n in F.toFilter, LevelsAt (D n) (Z n) (W n) (V n) r
      (warmup (Fintype.card ι) j) b η (fun i => u i n))
    (hv : Vanishes F D Z W (radius r (warmup (Fintype.card ι) j) (bands b)+1)) :
    ∃ o H, Schedule F D Z W V b r o H := by
  let d := Fintype.card ι
  let B := inflation d (q/p)
  let k := warmup d j
  have h₀ := levels_descend hs hη
  have h₁ := levels_grow hs hη hv
  obtain ⟨t, ht⟩ := select_bands h₀
  refine ⟨stride (radius r k (t 0)), height B u t,
    ⟨η, hη, hs.mono fun n hn => ⟨hn.sub, hn.large⟩⟩, fun i hi =>
      ht.grows h₁ (inflation_ge d H.decay) hi, ?_⟩
  intro i hi
  obtain ⟨a, ha⟩ := hCh (radius r k (t i+1))
  obtain ⟨l, hl⟩ := ht.estimates h₁ h₀ H.hC H.gap H.decay hi (hj i hi) a
  refine ⟨sight (radius r k (t 0)) (radius r k (t i)) r k, afterSteps d j l, fun N => ?_⟩
  filter_upwards [hs, he, ha, hl N] with n hn hf hA hN
  exact hN.criterion (i := t i) H hf.1 hf.2.2.2 hn.good hn.sub rfl rfl
    ((radius_incr r k).monotone (ht.incr.monotone (Nat.zero_le i)))
    (hn.bounds _ (ht.bound i hi.le).le) (hn.bounds _ (ht.bound 0 (Nat.zero_le b)).le)
    (hn.bounds _ (ht.bound i hi.le)) hA

end

/-! ## A uniform radius chosen before the step relation and all colors -/

section
variable {ι : Type} {m n k r : ℕ}

open Real
variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {D : ∀ n, Y n → Y n → Prop}
    {Z : ∀ n, X n → Y n} {V W : ∀ n, Finset (X n)} {b j o : ℕ} {u : ℕ → ℕ → ℝ} {F : Ultrafilter ℕ}
    {p q C η : ℝ}

variable [Fintype ι] [Nonempty ι] {σ : ℕ → ι → Type} {f : ∀ n, (i : ι) → X n → σ n i}

theorem Exponents.schedule (H : Exponents p q C) (ι : Type) [Fintype ι] [Nonempty ι]
    (b r : ℕ) :
    ∃ m : ℕ, ∀ {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
      {σ : ℕ → ι → Type} {f : ∀ n, (i : ι) → X n → σ n i}
      {D : ∀ n, Y n → Y n → Prop} {Z : ∀ n, X n → Y n}
      {W : ∀ n, Finset (X n)} {F : Ultrafilter ℕ} {c : ℝ}, 0 < c →
      (∀ᶠ n in F.toFilter, GraphData p q C (f n) (D n) (Z n) (W n) c) →
      TameBalls F D Z → Vanishes F D Z W m →
      ∃ V o H, Schedule F D Z W V b r o H := by
  obtain ⟨j, hj⟩ := choose_warmup (inflation_ge (Fintype.card ι) H.decay) H.gap H.decay b
  let k := warmup (Fintype.card ι) j
  refine ⟨radius r k (bands b)+1, ?_⟩
  intro X Y _ _ σ f D Z W F c hc he hCh hv
  obtain ⟨η, hη, V, u, hs⟩ := simultaneous_levels H hc he r k b
  exact ⟨V, schedule_of_levels H he hCh hj hη hs hv⟩

end

end
end VC
