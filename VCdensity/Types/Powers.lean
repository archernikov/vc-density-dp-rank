module

public import VCdensity.Types.Limits

/-! # Bounding independent failures by dp-rank -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Arbitrary countable powers of an invariant type -/

section
variable {L : Language.{0, 0}} {Ω α β ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {S : Set Ω}
    {b c d t u : Pack Ω}

theorem SameAt.range_pair {x y : α → Ω} {p : β → Ω}
    (h : Same L (Sum.elim p x) (Sum.elim p y)) : SameAt L (Set.range p) x y :=
  .of_params h Set.Subset.rfl

theorem sameAt_iff_small {x y : α → Ω} :
    SameAt L S x y ↔ ∀ b : Pack Ω, b.Fin → (b : Set Ω) ⊆ S → SameAt L b x y :=
  ⟨fun h _ _ hs => h.mono hs, SameAt.of_finite⟩

namespace Home
variable {M : Home L Ω}

theorem size_add (M : Home L Ω) (hs : #↥S ≤ #(M.Index)) (b : Pack Ω) :
    #↥(S ∪ (b : Set Ω)) ≤ #(M.Index) :=
  (mk_union_le _ _).trans (add_le_of_le (aleph0_le_mk _) hs (M.small ↥b))

namespace Law

variable [Countable α] {P : Law M α} {x : α → Ω} {X Y : ι → α → Ω}

theorem Gen.finite (h : ∀ b : Pack Ω, b.Fin → (b : Set Ω) ⊆ S → P.Gen b x) :
    P.Gen S x := by
  intro b hb
  obtain ⟨y, hy⟩ := P.draw b
  have hy' := hy.mono (show (b : Set Ω) ⊆ _ from Set.subset_union_right)
  have hx : SameAt L ((b : Set Ω) ∪ (P.base : Set Ω)) y x := by
    apply SameAt.of_finite
    intro c hc hcb
    let d := c.sub b
    have hd : (d : Set Ω) ⊆ b := Set.inter_subset_right
    have hz := h d (Pack.fin_sub hc _) (Set.Subset.trans hd hb)
    apply ((hy'.mono hd).enlarge.same hz.enlarge).mono
    intro z hz'
    exact (hcb hz').imp (fun hh => ⟨hz', hh⟩) id
  exact (hy'.congr (M.size_add (M.small ↥b) _) hx) b Set.Subset.rfl

theorem Gen.directed {l : Filter β} [l.NeBot] {s : β → Set Ω}
    (h : ∀ᶠ i in l, P.Gen (s i) x) (hs : ∀ z ∈ S, ∀ᶠ i in l, z ∈ s i) :
    P.Gen S x := by
  apply Gen.finite
  intro b hb hb'
  have he : ∀ᶠ i in l, (b : Set Ω) ⊆ s i :=
    (Set.Finite.eventually_all (I := (b : Set Ω)) hb (p := fun z i => z ∈ s i)).mpr
      (fun z hz => hs z (hb' hz))
  obtain ⟨i, hi, hj⟩ := (h.and he).exists
  exact hi.mono hj

variable [LinearOrder ι]

def subsetSeq (P : Law M α) (S : Set Ω) (X : ι → α → Ω) (F : Finset ι) :=
  P.Seq S (fun i : ↥F => X i.val)

theorem subsetSeq_iff {F : Finset ι} : P.subsetSeq S X F ↔
    ∀ i ∈ F, P.Gen (S ∪ {z | ∃ j ∈ F, j < i ∧ z ∈ Set.range (X j)}) (X i) := by
  have he (i : ↥F) : prev (fun j : ↥F => X j.val) i =
      {z | ∃ j ∈ F, j < i.val ∧ z ∈ Set.range (X j)} := by
    ext z
    rw [mem_prev]
    exact ⟨fun ⟨j, hj, k, hk⟩ => ⟨j.val, j.property, hj, k, hk⟩,
      fun ⟨j, hj, hj', k, hk⟩ => ⟨⟨j, hj⟩, hj', k, hk⟩⟩
  simp only [subsetSeq, Seq, he, Subtype.forall]

theorem subsetSeq.mono {F G : Finset ι} (h : P.subsetSeq S X F) (hg : G ⊆ F) :
    P.subsetSeq S X G := by
  apply subsetSeq_iff.mpr
  intro i hi
  apply (subsetSeq_iff.mp h i (hg hi)).mono
  apply Set.union_subset_union Set.Subset.rfl
  rintro z ⟨j, hj, hj', hz⟩
  exact ⟨j, hg hj, hj', hz⟩

theorem Seq.of_subsets (h : ∀ F : Finset ι, P.subsetSeq S X F) : P.Seq S X := by
  classical
  intro i
  let s (F : Finset ι) := S ∪ {z | ∃ j ∈ F, j < i ∧ z ∈ Set.range (X j)}
  apply Gen.directed (l := atTop) (s := s)
  · exact (eventually_ge_atTop ({i} : Finset ι)).mono fun F hi =>
      subsetSeq_iff.mp (h F) i (hi (Finset.mem_singleton_self _))
  rintro z (hz|hz)
  · exact Eventually.of_forall fun _ => Or.inl hz
  obtain ⟨j, hj, k, hk⟩ := mem_prev.mp hz
  exact (eventually_ge_atTop ({j} : Finset ι)).mono fun F hi =>
    Or.inr ⟨j, hi (Finset.mem_singleton_self _), hj, k, hk⟩

theorem finite_seq (P : Law M α) (t : Pack Ω) (F : Finset ι) :
    ∃ X : ι → α → Ω, P.subsetSeq (M.dom ∪ (t : Set Ω)) X F := by
  classical
  induction F using Finset.induction_on_max with
  | empty => exact ⟨fun _ => P.pt, subsetSeq_iff.mpr (by simp)⟩
  | insert i F hm ih =>
    obtain ⟨X, hX⟩ := ih
    obtain ⟨x, hx⟩ := P.draw (t ⊔ arr (fun j : ↥F => X j.val))
    let Y := Function.update X i x
    have eq (j) (hj : j ∈ F) : Y j = X j := Function.update_of_ne (hm j hj).ne _ _
    refine ⟨Y, subsetSeq_iff.mpr ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [show Y j = x from Function.update_self _ _ _]
      apply hx.mono
      rintro z ((hz|hz)|⟨k, hk, hk', l, rfl⟩)
      · exact .inl hz
      · exact .inr (.inl hz)
      have he := (Finset.mem_insert.mp hk).resolve_left hk'.ne
      rw [eq _ he]
      exact .inr (.inr ⟨(⟨k, he⟩, l), rfl⟩)
    · rw [eq _ hj]
      apply (subsetSeq_iff.mp hX j hj).mono
      apply Set.union_subset_union Set.Subset.rfl
      rintro z ⟨k, hk, hk', l, rfl⟩
      have he := (Finset.mem_insert.mp hk).resolve_left (lt_trans hk' (hm _ hj)).ne
      exact ⟨k, he, hk', l, by rw [eq _ he]⟩

theorem sequence (P : Law M α) (t : Pack Ω) (ι : Type) [LinearOrder ι] [Countable ι] :
    ∃ X : ι → α → Ω, P.Seq (M.dom ∪ (t : Set Ω)) X := by
  classical
  choose Z hZ using fun F : Finset ι => P.finite_seq t F
  let w := Ultrafilter.of (atTop : Filter (Finset ι))
  let S := M.dom ∪ (t : Set Ω)
  let s := (Subtype.val : ↥S → Ω)
  obtain ⟨q, hq⟩ := M.limit t w (fun F => Function.uncurry (Z F))
  let X (i : ι) (j : α) := q (i, j)
  refine ⟨X, Seq.of_subsets ?_⟩
  intro F
  let r : ↥F × α → ι × α := fun u => (u.1.val, u.2)
  have hh : SameAt L S (Function.uncurry (fun i : ↥F => Z F i.val))
      (Function.uncurry (fun i : ↥F => X i.val)) := by
    apply TypeLimit.eq (TypeLimit.const _) ((hq s (fun j => j.property)).elim id r)
    have he : ∀ᶠ G : Finset ι in w, F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    exact he.mono fun G hg => Seq.same (hZ F) ((hZ G).mono hg)
  obtain ⟨f, hf, hft, eq⟩ := M.move hh
  have h := Seq.fix (hZ F) (hf.mono P.inside) (hf.union hft)
  have he : (fun j : ↥F => f ∘ Z F j.val) = (fun j : ↥F => X j.val) :=
    funext fun j => funext fun k => congrFun eq (j, k)
  rw [he] at h
  exact h

end Law
end Home

end

/-! ## Products along an order -/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {S : Set Ω}
    {b t u : Pack Ω}

namespace Pack

theorem mem_sup_finset {F : Finset ι} {p : ι → Pack Ω} {z : Ω} :
    z ∈ F.sup p ↔ ∃ i ∈ F, z ∈ p i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F _ ih => simp [Finset.sup_insert, ih]

theorem fin_sup_finset {F : Finset ι} {p : ι → Pack Ω}
    (h : ∀ i ∈ F, (p i).Fin) : (F.sup p).Fin := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (fin_bot (Ω := Ω))
  | insert i F _ ih =>
    rw [Finset.sup_insert]
    exact (h _ (Finset.mem_insert_self _ _)).sup (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Pack

theorem arr_eq_join [Countable ι] [Countable α] (X : ι → α → Ω) :
    arr X = Pack.join (fun i => Pack.of (X i)) := by
  apply SetLike.ext
  simp only [mem_arr, Pack.mem_join, Pack.mem_of, implies_true]

namespace Home.Law
variable {M : Home L Ω} [Countable α] {P : Law M α} {x : α → Ω} {X : ι → α → Ω}

theorem Gen.image (h : P.Gen (M.dom ∪ S) x) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ f ∘ P.pt = x :=
  M.move_base ((h.mono Set.subset_union_left).in_base)

theorem Gen.tame (h : P.Gen S x) (hp : Tame L (Pack.of P.pt)) :
    Tame L (Pack.of x) := by
  obtain ⟨f, _, _, eq⟩ := h ⊥ (Set.empty_subset _) (Language.Equiv.refl _ _)
    (Fix.refl _ _) (by rw [Pack.act_refl]; exact M.in_bot)
  rw [← eq, ← Pack.act_of] at hp
  simpa only [Pack.act_symm] using hp.act f.symm

theorem Gen.low {r : ℕ} (h : P.Gen S x) (hp : Low L r (Pack.of P.pt)) :
    Low L r (Pack.of x) := by
  obtain ⟨f, _, _, eq⟩ := h ⊥ (Set.empty_subset _) (Language.Equiv.refl _ _)
    (Fix.refl _ _) (by rw [Pack.act_refl]; exact M.in_bot)
  rw [← eq, ← Pack.act_of] at hp
  simpa only [Pack.act_symm] using hp.act f.symm

namespace Seq
variable [LinearOrder ι]

theorem gen (h : P.Seq S X) (i : ι) : P.Gen S (X i) :=
  (h i).mono Set.subset_union_left

theorem tame [Countable ι] (h : P.Seq S X) (hp : Tame L (Pack.of P.pt)) :
    Tame L (arr X) := by
  rw [arr_eq_join]
  exact Tame.join fun i => (h.gen i).tame hp

theorem last (h : P.Seq (M.dom ∪ (t : Set Ω)) X) (i : ι) (F : Finset ι)
    (hm : ∀ j ∈ F, j < i) :
    M.Free (Pack.of (X i)) (t ⊔ F.sup (fun j => Pack.of (X j))) := by
  suffices P.Gen (M.dom ∪ ((t ⊔ F.sup (fun j => Pack.of (X j)) : Pack Ω) : Set Ω)) (X i) from
    this.over.1
  apply (h i).mono
  rintro z (hz|hz)
  · exact .inl (.inl hz)
  rcases Pack.mem_sup.mp hz with hz|hz
  · exact .inl (.inr hz)
  obtain ⟨j, hj, k, hk⟩ := Pack.mem_sup_finset.mp hz
  exact .inr (mem_prev.mpr ⟨j, hm _ hj, k, hk⟩)

theorem free_finite (h : P.Seq (M.dom ∪ (t : Set Ω)) X) (F : Finset ι) :
    M.Free (F.sup (fun j => Pack.of (X j))) t := by
  classical
  induction F using Finset.induction_on_max with
  | empty => simpa using M.bot_free t
  | insert i F hm ih =>
    rw [Finset.sup_insert, sup_comm]
    exact ih.product (h.last i F hm)

theorem free [Countable ι] (h : P.Seq (M.dom ∪ (t : Set Ω)) X) :
    M.Free (arr X) t := by
  rw [arr_eq_join]
  apply Free.finite_left
  intro b hb hba
  obtain ⟨F, hF⟩ := Pack.join_finite hb hba
  exact (h.free_finite F).left hF

theorem distant_finite (h : P.Seq (M.dom ∪ (t : Set Ω)) X) (F : Finset ι)
    (hd : M.Distant (Pack.of P.pt) b) :
    M.Distant (F.sup (fun j => Pack.of (X j))) b := by
  classical
  induction F using Finset.induction_on_max with
  | empty => simpa using M.bot_distant b
  | insert i F hm ih =>
    obtain ⟨f, hf, he⟩ := (h.gen i).image
    rw [Finset.sup_insert, sup_comm]
    have he' := hd.act_left hf
    rw [Pack.act_of, he] at he'
    exact ih.product he' ((h.last i F hm).right le_sup_right)

theorem distant_inv [Countable ι] (h : P.Seq (M.dom ∪ (t : Set Ω)) X)
    (hb : M.Inv b) (hd : M.Distant (Pack.of P.pt) b) : M.Distant (arr X) b := by
  apply Distant.finite_left_inv hb
  rw [arr_eq_join]
  intro u hu hux
  obtain ⟨F, hF⟩ := Pack.join_finite hu hux
  exact (h.distant_finite F hd).left hF

theorem fin [Finite ι] (h : P.Seq S X) (hp : (Pack.of P.pt).Fin) : (arr X).Fin := by
  rw [arr_eq_join]
  apply Pack.fin_join
  intro i
  obtain ⟨f, _, _, eq⟩ := h.gen i ⊥ (Set.empty_subset _) (Language.Equiv.refl _ _)
    (Fix.refl _ _) (by rw [Pack.act_refl]; exact M.in_bot)
  rw [← eq, ← Pack.act_of] at hp
  simpa only [Pack.act_symm] using hp.act f.symm

end Seq
end Home.Law

end

/-! ## The rank bound for broken rows

We use arrays indexed by ℕ. Moving a broken pair into the middle of
each row supplies room on both sides. Outside the designated position
two out of three consecutive entries have equal truth values. This
gives exact singletons by one exclusive disjunction per row.
-/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S T : Set Ω}
    {a b d u : Pack Ω} {m n k d r : ℕ} {T₀ : L.Theory} {p : Set (L.Formula (Fin m))}
    {x : Fin m → Ω}

def Rows (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (S : Set Ω)
    {I : Type} {J : I → Type} (Z : ∀ i, ℕ → J i → Ω) : Prop :=
  ∀ e : I → ℕ → ℕ, (∀ i, StrictMono (e i)) →
    ∃ f : Ω ≃[L] Ω, Fix f S ∧ ∀ i j, f ∘ Z i j = Z i (e i j)

def Broken (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (S : Set Ω)
    (a : Pack Ω) (x y : α → Ω) : Prop :=
  ¬SameAt L (S ∪ (a : Set Ω)) x y

theorem Broken.mono {u v : α → Ω} (h : Broken L S a u v) (hs : S ⊆ T) (ha : a ≤ b) :
    Broken L T b u v := fun e => h (e.mono (Set.union_subset_union hs ha))

theorem Broken.test {u v : α → Ω} (h : Broken L S a u v) (ha : a ≤ Pack.of x) :
    ∃ (k : ℕ) (θ : L.Formula (Fin m ⊕ Fin k)) (d : (α → Ω) → Fin k → Ω),
      (∀ (f : Ω ≃[L] Ω), Fix f S → ∀ z, f ∘ d z = d (f ∘ z)) ∧
      ¬(Holds θ x (d u) ↔ Holds θ x (d v)) := by
  let b := (Subtype.val : ↥S → Ω)
  have hn : ¬Same L (Sum.elim x (Sum.elim b u)) (Sum.elim x (Sum.elim b v)) := by
    intro he
    apply h
    apply he.of_rel
    rintro (z|j)
    · rcases z.property with hz|hz
      · exact ⟨.inr (.inl ⟨z.val, hz⟩), rfl, rfl⟩
      obtain ⟨i, hi⟩ := ha hz
      exact ⟨.inl i, hi.symm, hi.symm⟩
    exact ⟨.inr (.inr j), rfl, rfl⟩
  unfold Same at hn
  obtain ⟨φ, hφ⟩ := not_forall.mp hn
  obtain ⟨k, r, θ, hr⟩ := test_left_fin φ
  refine ⟨k, θ, fun z => Sum.elim b z ∘ r, ?_, ?_⟩
  · intro f hf z
    funext i
    simp only [Function.comp_apply]
    cases r i with
    | inl j => exact hf j.val j.property
    | inr j => rfl
  exact fun e => hφ ((hr _ _ _).trans (e.trans (hr _ _ _).symm))

namespace Rows

theorem two_equal (P : ℕ → Prop) (n : ℕ) :
    ∃ l r : ℕ, n ≤ l ∧ l < r ∧ r ≤ n+2 ∧ (P l ↔ P r) := by
  by_cases h : P n ↔ P (n+1)
  · exact ⟨n, n+1, le_rfl, by omega, by omega, h⟩
  by_cases g : P n ↔ P (n+2)
  · exact ⟨n, n+2, le_rfl, by omega, by omega, g⟩
  exact ⟨n+1, n+2, by omega, by omega, le_rfl, by tauto⟩

theorem select (P : ℕ → Prop) (i : Fin n) (h : ¬(P (3*n) ↔ P (3*n+1))) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ j : Fin n,
      (¬(P (e (2*j.val)) ↔ P (e (2*j.val+1)))) ↔ i = j := by
  let k := fun j => if j < i.val then 3*j else 3*n+3*(j-i.val)
  have hk (j l : ℕ) (hl : j < l) : k j + 2 < k l := by
    unfold k
    split_ifs <;> omega
  have pair (j : ℕ) : ∃ a b, k j ≤ a ∧ a < b ∧ b ≤ k j+2 ∧
      (¬(P a ↔ P b) ↔ i.val = j) := by
    by_cases e : i.val = j
    · subst j
      have he : k i.val = 3*n := by simp [k]
      exact ⟨3*n, 3*n+1, by omega, by omega, by omega, iff_of_true h rfl⟩
    obtain ⟨l, r, hl, hr, he, hp⟩ := two_equal P (k j)
    exact ⟨l, r, hl, hr, he, iff_of_false (not_not.mpr hp) e⟩
  choose a b ha hab hb hp using pair
  let e (l : ℕ) := if l%2 = 0 then a (l/2) else b (l/2)
  refine ⟨e, strictMono_nat_of_lt_succ ?_, fun j => ?_⟩
  · intro l
    by_cases he : l%2 = 0
    · simpa only [e, ite_eq_left he, ite_eq_right (show (l+1)%2 ≠ 0 by omega),
        show (l+1)/2 = l/2 by omega] using hab (l/2)
    · have h₁ := hk (l/2) ((l+1)/2) (by omega)
      have h₂ := hb (l/2)
      have h₃ := ha ((l+1)/2)
      simp only [e, ite_eq_right he, ite_eq_left (show (l+1)%2 = 0 by omega)]
      omega
  · have eq₁ : e (2*j.val) = a j.val := by
      unfold e
      rw [ite_eq_left (by omega), show 2*j.val/2 = j.val by omega]
    have eq₂ : e (2*j.val+1) = b j.val := by
      unfold e
      rw [ite_eq_right (by omega), show (2*j.val+1)/2 = j.val by omega]
    rw [eq₁, eq₂, hp, Fin.ext_iff]

variable {I : Type} {J : I → Type} {Z : ∀ i, ℕ → J i → Ω}

theorem restrict (h : Rows L S Z) {ι : Type} (e : ι ↪ I) :
    Rows L S (fun i => Z (e i)) := by
  classical
  intro k hk
  let g := Function.extend e k (fun _ => id)
  have hg (i) : StrictMono (g i) := by
    by_cases he : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := he
      rw [show g (e j) = k j from e.injective.extend_apply _ _ _]
      exact hk _
    simp only [g, Function.extend, dite_eq_right he]
    exact strictMono_id
  obtain ⟨f, hf, hh⟩ := h g hg
  exact ⟨f, hf, fun i j => by simpa only [g, e.injective.extend_apply] using hh (e i) j⟩

theorem pattern [Nonempty Ω] [Ω ⊨ T₀]
    {J : Fin d → Type} {Z : ∀ i, ℕ → J i → Ω}
    (h : Rows L S Z) (ha : a ≤ Pack.of x) (hx : Realizes p x)
    (hb : ∀ i, Broken L S a (Z i 0) (Z i 1)) : Depth T₀ p d := by
  choose k θ D hD hd using fun i => (hb i).test ha
  refine ⟨fun i => k i + k i, fun i => change (θ i), fun n => ?_⟩
  let b (i : Fin d) (j : ℕ) := D i (Z i j)
  refine ⟨Theory.ModelType.of _ Ω,
    fun i j => Fin.append (b i (2*j.val)) (b i (2*j.val+1)), fun v => ?_⟩
  obtain ⟨g, hg, hge⟩ := h (fun _ j => 3*n+j)
    (fun _ _ _ h' => Nat.add_lt_add_left h' _)
  have hg' (i j) : g ∘ b i j = b i (3*n+j) := by
    unfold b
    rw [hD i g hg, hge]
  let P (i : Fin d) (j : ℕ) := Holds (θ i) (g ∘ x) (b i j)
  have diff (i) : ¬(P i (3*n) ↔ P i (3*n+1)) := by
    unfold P
    have er : g ∘ b i 0 = b i (3*n) := hg' i 0
    rw [← er, ← hg' i 1, holds_act, holds_act]
    exact hd i
  choose e he hs using fun i => select (P i) (v i) (diff i)
  obtain ⟨l, hl, hle⟩ := h e he
  have hl' (i j) : l ∘ b i j = b i (e i j) := by
    unfold b
    rw [hD i l hl, hle]
  refine ⟨l.symm ∘ g ∘ x, (hx.act g).act l.symm, fun i j => ?_⟩
  change Holds (change (θ i)) (l.symm ∘ g ∘ x)
    (Fin.append (b i (2*j.val)) (b i (2*j.val+1))) ↔ v i = j
  rw [holds_change]
  have aux (m) : Holds (θ i) (l.symm ∘ g ∘ x) (b i m) ↔ P i (e i m) := by
    unfold P
    rw [← hl' i m, ← holds_act l (x := l.symm ∘ g ∘ x) (b := b i m)]
    rw [show l ∘ (l.symm ∘ g ∘ x) = g ∘ x by funext i; exact l.apply_symm_apply _]
  rw [aux, aux]
  exact hs i j

theorem bound [Nonempty Ω] [Fintype I] (h : Rows L S Z) (ha : Low L r a)
    (hb : ∀ i, Broken L S a (Z i 0) (Z i 1)) : Fintype.card I ≤ r := by
  obtain ⟨m, x, p, hx, hp, hr⟩ := ha
  let e := (Fintype.equivFin I).symm.toEmbedding
  by_contra! hn
  exact hr (((h.restrict e).pattern hx hp (fun i => hb (e i))).mono hn)

end Rows

end

/-! ## Extending the first entry of a broken row -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {S : Set Ω}
    {a b d t u : Pack Ω} {M : Home L Ω} {C : Pack Ω}

namespace Home

theorem Law.Seq.cons [Countable α] {P : Law M α} {x : α → Ω} {X : ℕ → α → Ω}
    (h : P.Seq (S ∪ Set.range x) X) (hx : P.Gen S x) :
    P.Seq S (fun n => Nat.casesOn n x X) := by
  rintro (_|i)
  · apply hx.mono
    rintro y (hy|hy)
    · exact hy
    obtain ⟨j, hj, _⟩ := mem_prev.mp hy
    omega
  apply (h i).mono
  rintro y (hy|hy)
  · exact .inl (.inl hy)
  obtain ⟨j, hj, k, rfl⟩ := mem_prev.mp hy
  cases j with
  | zero => exact .inl (.inr ⟨k, rfl⟩)
  | succ j => exact .inr (mem_prev.mpr ⟨j, Nat.lt_of_succ_lt_succ hj, k, rfl⟩)

theorem Law.Seq.shift [Countable α] {P : Law M α} {X : ℕ → α → Ω}
    (h : P.Seq (M.dom ∪ (t : Set Ω)) X) {e : ℕ → ℕ} (he : StrictMono e) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f t ∧ ∀ j, f ∘ X j = X (e j) := by
  obtain ⟨f, hf, hft, h'⟩ := M.move (h.same (h.comp he))
  exact ⟨f, hf, hft, fun i => funext fun j => congrFun h' (i, j)⟩

theorem Free.broken {x : ↥a → Ω} (h : M.Free (Pack.of x) (t ⊔ b))
    (hn : ¬M.Free a (t ⊔ b)) :
    Broken L (M.dom ∪ (t : Set Ω)) b (Subtype.val : ↥a → Ω) x := by
  intro he
  rw [Set.union_assoc, ← Pack.coe_sup] at he
  obtain ⟨f, hf, hft, hx⟩ := M.move he
  rw [← hx, ← Pack.act_of, Pack.of_val] at h
  apply hn
  simpa only [Pack.act_symm] using h.act_left hf.symm hft.symm

/-- The tail is drawn over all the data, including the tuple which
breaks the row. We only need commutation with invariant types here. -/
theorem Free.row (h : M.Free a t) (hc : C ≤ t) (hn : ¬M.Free a (C ⊔ b)) :
    ∃ (Z : ℕ → ↥a → Ω) (u : Pack Ω),
      Broken L (M.dom ∪ (C : Set Ω)) b (Z 0) (Z 1) ∧
      (∀ e : ℕ → ℕ, StrictMono e → ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f t ∧
        ∀ j, f ∘ Z j = Z (e j)) ∧
      arr Z = a ⊔ u ∧ M.Free u (t ⊔ a) ∧
      (∀ d, M.Inv d → M.Distant a d → M.Distant u d) := by
  have h' : M.Inv (Pack.of (Subtype.val : ↥a → Ω)) := by rw [Pack.of_val]; exact h.inv
  obtain ⟨P, hP⟩ := h'.law
  have eq : Pack.of P.pt = a := by rw [hP, Pack.of_val]
  obtain ⟨Y, hY⟩ := P.sequence (t ⊔ a ⊔ b) ℕ
  let Z (n : ℕ) : ↥a → Ω := Nat.casesOn n P.pt Y
  have hZ : P.Seq (M.dom ∪ (t : Set Ω)) Z := by
    apply Law.Seq.cons _ (P.principal (by rw [eq]; exact h))
    apply hY.mono
    rw [← show (Pack.of P.pt : Set Ω) = Set.range P.pt from rfl, eq, Set.union_assoc]
    exact Set.union_subset_union Set.Subset.rfl (show t ⊔ a ≤ t ⊔ a ⊔ b from le_sup_left)
  refine ⟨Z, arr Y, ?_, fun _ he => hZ.shift he, ?_, hY.free.right le_sup_left, ?_⟩
  · have he := ((hY.gen 0).over.1).right
      (show C ⊔ b ≤ t ⊔ a ⊔ b from sup_le_sup (hc.trans le_sup_left) le_rfl)
    change Broken L _ b P.pt (Y 0)
    rw [hP]
    exact he.broken hn
  · apply le_antisymm
    · apply arr_le
      rintro (_|j)
      · exact eq.le.trans le_sup_left
      exact (le_arr Y j).trans le_sup_right
    exact sup_le (eq.ge.trans (le_arr Z 0)) (arr_le fun j => le_arr Z (j+1))
  · intro d hi hd
    exact hY.distant_inv hi (by rwa [eq])

end Home

end

/-! ## From independent failures to broken rows

Adjoin one whole tail at a time. A shift of the new row maps the
enlarged parameter set into itself. Stationarity therefore lifts it
to a map fixing the tails constructed afterwards.
-/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b d t u : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {F : Finset ι} {U : ι → Pack Ω} {i j : ι}

def Shiftable (M : Home L Ω) (t : Pack Ω) (F : Finset ι)
    {J : ι → Type} (Z : ∀ i, ℕ → J i → Ω) :=
  ∀ e : ι → ℕ → ℕ, (∀ i, StrictMono (e i)) →
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f t ∧ ∀ i ∈ F, ∀ j, f ∘ Z i j = Z i (e i j)

theorem shift_lift [Countable α] {X : ℕ → α → Ω} {e : ℕ → ℕ}
    (hf : Fix f M.dom) (ht : Fix f t) (he : ∀ i, f ∘ X i = X (e i))
    (hb : M.Free b (t ⊔ arr X)) :
    ∃ g : Ω ≃[L] Ω, Fix g M.dom ∧ Fix g t ∧ Fix g b ∧ ∀ i, g ∘ X i = X (e i) := by
  have hm : f • arr X ≤ arr X := by
    rw [arr_act]
    exact arr_le fun i => by rw [he]; exact le_arr _ _
  have hl : f • (t ⊔ arr X) ≤ t ⊔ arr X := by
    rw [Pack.act_sup, ht.act]
    exact sup_le_sup le_rfl hm
  obtain ⟨g, hg, hgb, eg⟩ := hb.hold hf (hb.right hl)
  refine ⟨g, hg, fun z hz => (eg (show z ∈ t ⊔ arr X from .inl hz)).trans (ht _ hz), hgb, ?_⟩
  intro i
  funext j
  exact (eg (show X i j ∈ t ⊔ arr X from .inr ⟨(i, j), rfl⟩)).trans (congrFun (he i) j)

theorem Shiftable.insert [DecidableEq ι] {J : ι → Type} [∀ j, Countable (J j)]
    {Z : ∀ i, ℕ → J i → Ω} {X : ℕ → J i → Ω} (hi : i ∉ F)
    (h : M.Shiftable (t ⊔ arr X) F Z)
    (hx : ∀ e : ℕ → ℕ, StrictMono e → ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f (t ⊔ a : Pack Ω) ∧
      ∀ j, f ∘ X j = X (e j))
    (hb : M.Free b (t ⊔ a ⊔ arr X)) (hz : ∀ j ∈ F, arr (Z j) ≤ a ⊔ b) :
    M.Shiftable t (insert i F) (Function.update Z i X) := by
  intro e he
  obtain ⟨f, hf, hft, ef⟩ := hx (e i) (he i)
  obtain ⟨g, hg, hgt, hgb, eg⟩ := shift_lift hf hft ef hb
  obtain ⟨k, hk, hkt, ek⟩ := h e he
  refine ⟨k.comp g, hg.trans hk, (hgt.le le_sup_left).trans (hkt.le le_sup_left), ?_⟩
  intro j hj n
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rw [Function.update_self]
    funext l
    exact (congrArg k (congrFun (eg n) l)).trans (hkt _ (.inr ⟨(e j n, l), rfl⟩))
  · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    have hs := ((hgt.le le_sup_right).sup hgb).le (hz j hj)
    funext l
    exact (congrArg k (hs _ ⟨(n, l), rfl⟩)).trans (congrFun (ek j hj n) l)

theorem Cross.array (h : M.Cross t F U) (hc : C ≤ t)
    (hn : ∀ i ∈ F, ¬M.Free (U i) (C ⊔ b)) :
    ∃ (Z : ∀ i, ℕ → ↥(U i) → Ω) (d : Pack Ω),
      (∀ i ∈ F, Broken L (M.dom ∪ (C : Set Ω)) b (Z i 0) (Z i 1)) ∧
      M.Shiftable t F Z ∧ (∀ i ∈ F, arr (Z i) ≤ F.sup U ⊔ d) ∧ M.Free d (t ⊔ F.sup U) := by
  classical
  induction F using Finset.induction_on generalizing t with
  | empty =>
    exact ⟨fun _ _ => Subtype.val, ⊥, by simp,
      fun _ _ => ⟨_, Fix.refl L _, Fix.refl L _, by simp⟩, by simp, M.bot_free _⟩
  | insert i F hi ih =>
    have hs := Finset.subset_insert i F
    have h₀ := Finset.mem_insert_self i F
    have h₁ := h i h₀ F hs hi
    obtain ⟨X, u, hx, he, eq, hu, hd⟩ := h₁.row (hc.trans le_sup_left) (hn i h₀)
    have h₂ : M.Cross (t ⊔ U i) F U := by
      have hh := h.split (Finset.singleton_subset_iff.mpr h₀) hs
        (Finset.disjoint_singleton_left.mpr hi)
      simpa using hh
    have h₃ : M.Cross (t ⊔ arr X) F U := by
      rw [eq, ← sup_assoc]
      apply h₂.extend
      · rw [sup_right_comm t]; exact hu
      intro j hj
      have hj' := h.pair h₀ (hs hj) (show i ≠ j from fun e => hi (e.symm ▸ hj))
      have hv := hj'.snd.inv
      exact (hd _ hv hj'.distant).symm hv
    obtain ⟨Z, d, hz, hsh, hle, hfree⟩ := ih h₃ (hc.trans le_sup_left) (fun j hj => hn j (hs hj))
    have hb : M.Free d (t ⊔ F.sup U ⊔ arr X) := by rw [sup_right_comm t]; exact hfree
    refine ⟨Function.update Z i X, u ⊔ d, ?_, Shiftable.insert hi hsh he hb hle, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [Function.update_self]; exact hx
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact hz j hj
    · intro j hj
      rw [Finset.sup_insert]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [Function.update_self, eq]; exact sup_le_sup le_sup_left le_sup_left
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      exact (hle j hj).trans (sup_le_sup le_sup_right le_sup_right)
    · rw [Finset.sup_insert, sup_comm (U i), ← sup_assoc]
      exact hu.product (by rw [eq, ← sup_assoc] at hb; exact hb)

theorem Cross.bound [Nonempty Ω] {r : ℕ} (h : M.Cross t F U) (hr : Low L r b)
    (hn : ∀ i ∈ F, ¬M.Free (U i) (t ⊔ b)) : F.card ≤ r := by
  classical
  obtain ⟨Z, d, hb, hs, _, _⟩ := h.array le_rfl hn
  have hZ : Rows L (M.dom ∪ (t : Set Ω)) (fun i : ↥F => Z i.val) := by
    intro e he
    let k (i) := if h : i ∈ F then e ⟨i, h⟩ else id
    have hk (i) : StrictMono (k i) := by
      unfold k
      split
      · exact he _
      exact strictMono_id
    obtain ⟨f, hf, hft, hh⟩ := hs k hk
    exact ⟨f, hf.union hft, fun i j => by simpa only [k, dite_eq_left i.property] using hh _ i.property j⟩
  simpa only [Fintype.card_coe] using hZ.bound hr (fun i => hb _ i.property)

end Home

end

end
end VC
