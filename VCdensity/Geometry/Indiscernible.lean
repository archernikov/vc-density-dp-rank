module

public import VCdensity.Geometry.Orbits

/-! # Uniform rank on indiscernible configurations -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Uniform finite rank on indiscernible sequences -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a u : Pack Ω}

structure Uniform (N : Matroid α) (Y : Set α) (n : ℕ) : Prop where
  ground : Y ⊆ N.E
  full : ∀ F : Finset α, (F : Set _) ⊆ Y → F.card = n → N.Indep F
  bound : ∀ F : Finset α, (F : Set _) ⊆ Y → N.Indep F → F.card ≤ n

theorem Uniform.span {N : Matroid α} {Y : Set α} {n : ℕ} (h : Uniform N Y n)
    {F : Finset α} (hs : (F : Set _) ⊆ Y) (hc : F.card = n) : Y ⊆ N.closure F := by
  classical
  intro a ha
  by_contra he
  obtain ⟨hi, hn⟩ := ((h.full F hs hc).notMem_closure_iff (h.ground ha)).mp he
  have hh := h.bound (insert a F) (by rw [Finset.coe_insert]; exact Set.insert_subset ha hs)
    (by rwa [Finset.coe_insert])
  rw [Finset.card_insert_of_notMem hn, hc] at hh
  exact Nat.not_succ_le_self _ hh

variable {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {p : Pack Ω} {n r : ℕ} {F G : Finset (Pack Ω)}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]
variable [Countable α] {X : ℕ → α → Ω} {P : ℕ → Pack Ω}

theorem direct_inj (h : Indisc L (M.dom ∪ (C : Set Ω)) X)
    (he : ∀ i, P i = Pack.of (X i)) (hd : Direct (M.geom C) {P 0} {P 1}) :
    Function.Injective P := by
  have hh {i j} (hij : i < j) : P i ≠ P j := by
    obtain ⟨f, _, _, hf, hg⟩ := h.pair Nat.zero_lt_one hij
    have hne : P 0 ≠ P 1 := by simpa using hd.disj
    have hh := (Pack.rot f).injective.ne hne
    simpa only [he, Pack.rot_act, Pack.act_of, hf, hg] using hh
  exact fun i j hij => le_antisymm (le_of_not_gt (fun e => hh e hij.symm))
    (le_of_not_gt (fun e => hh e hij))

omit [Nonempty Ω] in
theorem enumerate (P : ℕ → Pack Ω) {F : Finset (Pack Ω)}
    (hs : (F : Set _) ⊆ Set.range P) (hc : F.card = n) :
    ∃ p : Fin n → ℕ, StrictMono p ∧ Set.range (P ∘ p) = F := by
  let g := Function.invFun P
  have hg (x) (hx : x ∈ F) : P (g x) = x := Function.invFun_eq (hs hx)
  have hi : Set.InjOn g F := fun x hx y hy h =>
    (hg x hx).symm.trans ((congrArg P h).trans (hg y hy))
  have hF : (F.image g).card = n := (Finset.card_image_of_injOn hi).trans hc
  refine ⟨_, ((F.image g).orderEmbOfFin hF).strictMono, ?_⟩
  rw [Set.range_comp, Finset.range_orderEmbOfFin, Finset.coe_image, Set.image_image]
  exact Set.image_congr (show Set.EqOn (fun x => P (g x)) id F from fun _ hh => hg _ hh)
    |>.trans (Set.image_id _)

theorem uniform (h : Indisc L (M.dom ∪ (C : Set Ω)) X)
    (he : ∀ i, P i = Pack.of (X i)) (hp : M.Probe C p)
    (hs : ∀ i, P i ∈ M.region C p) (hd : Direct (M.geom C) {P 0} {P 1}) :
    ∃ n, 2 ≤ n ∧ Uniform (M.geom C) (Set.range P) n := by
  have hsub : Set.range P ⊆ M.region C p := Set.range_subset_iff.mpr hs
  have hh : Set.range P ⊆ (M.geom C).E := fun _ e => (hsub e).1
  let Q (n : ℕ) := ∃ F : Finset (Pack Ω), (F : Set _) ⊆ Set.range P ∧
    (M.geom C).Indep F ∧ F.card = n
  have h₂ : Q 2 := by
    have hne : P 0 ≠ P 1 := by simpa using hd.disj
    refine ⟨{P 0, P 1}, ?_, ?_, by simp [hne]⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
    simpa only [Finset.coe_insert, Finset.coe_singleton, Set.singleton_union] using hd.indep
  obtain ⟨r, hr⟩ := hp.low
  have hb (n) (hn : Q n) : n ≤ r := by
    obtain ⟨F, hF, hi, rfl⟩ := hn
    exact (indep_iff.mp hi).bound hr (hF.trans hsub)
  obtain ⟨n, ⟨F, hF, hi, hc⟩, hm⟩ := greatest (P := Q) ⟨2, h₂⟩ hb
  refine ⟨n, hm _ h₂, hh, ?_, fun F hf hi => hm _ ⟨F, hf, hi, rfl⟩⟩
  intro G hG hg
  obtain ⟨u, hu, eu⟩ := enumerate P hF hc
  obtain ⟨v, hv, ev⟩ := enumerate P hG hg
  obtain ⟨f, hf, hc, eq⟩ := h.move hu hv
  have e : Pack.rot f ∘ (P ∘ u) = P ∘ v := by
    funext i
    simp only [Function.comp_apply, Pack.rot_act, he, Pack.act_of, eq]
  rw [← eu] at hi
  have hi' := indep_act hf hc hi
  rwa [← Set.range_comp, e, ev] at hi'

end Home

end

/-! ## Extracting the required closure tests from uniform rank -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {d : Pack Ω}

namespace Uniform
variable {n : ℕ} {Y : Set α} {N : Matroid α} {F : Finset α} {x y d e : α}

theorem pair (h : Uniform N Y n) (hs : (F : Set _) ⊆ Y) (hc : F.card + 2 = n)
    (hx : x ∈ Y) (hy : y ∈ Y) (hn : x ≠ y) (hx' : x ∉ F) (hy' : y ∉ F) :
    Direct N {x} (insert y F) ∧ Y ⊆ N.closure (insert x (insert y F)) := by
  classical
  have hn' : x ∉ insert y F := by simp [hn, hx']
  have hk : (insert x (insert y F)).card = n := by
    rw [Finset.card_insert_of_notMem hn', Finset.card_insert_of_notMem hy']
    exact hc
  have hs' : (↑(insert x (insert y F)) : Set α) ⊆ Y := by
    rw [Finset.coe_insert, Finset.coe_insert]
    exact Set.insert_subset hx (Set.insert_subset hy hs)
  refine ⟨⟨by simp [hn, hx'], ?_⟩, ?_⟩
  · simpa only [Finset.coe_insert, Set.singleton_union] using h.full _ hs' hk
  simpa only [Finset.coe_insert] using h.span hs' hk

theorem triangle (h : Uniform N Y n) (hs : (F : Set _) ⊆ Y) (hc : F.card + 2 = n)
    (hx : x ∈ Y) (hy : y ∈ Y) (hd : d ∈ Y) (he : e ∈ Y)
    (hx' : x ∉ F) (hy' : y ∉ F) (hd' : d ∉ F) (he' : e ∉ F)
    (hxy : x ≠ y) (hxd : x ≠ d) (hyd : y ≠ d) (hde : d ≠ e) :
    Triangle N F x y d e := by
  have h₀ := h.pair hs hc hx hy hxy hx' hy'
  have h₁ := h.pair hs hc hx hd hxd hx' hd'
  have h₂ := h.pair hs hc hy hd hyd hy' hd'
  have h₃ := h.pair hs hc hd he hde hd' he'
  exact ⟨h₁.1, h₃.1, h₀.2 hd, h₀.2 he, h₁.2 hy, h₂.2 hx⟩

end Uniform

end

/-! ## The finite configuration with an infinite row -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {p : Pack Ω} {n : ℕ} {F G : Finset (Pack Ω)}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]
variable [Countable α] {X : ℕ → α → Ω} {P : ℕ → Pack Ω}

structure Scene (M : Home L Ω) (C : Pack Ω) (G F : Finset (Pack Ω)) (a b : Pack Ω)
    {α : Type} [Countable α] (X : ℕ → α → Ω) : Prop where
  shape : (G : Set (Pack Ω)) = insert a (insert b (F : Set (Pack Ω)))
  joint : M.Joint C G
  link : M.Linked C a b
  tail : Indisc L (M.dom ∪ ((C ⊔ G.sup id : Pack Ω) : Set Ω)) X
  face : Triangle (M.geom C) (F : Set _) a b (Pack.of (X 0)) (Pack.of (X 1))

theorem Scene.act (h : M.Scene C G F a b X) (hf : Fix f M.dom) (hc : Fix f C) :
    M.Scene C (G.image (Pack.rot f)) (F.image (Pack.rot f))
      (f • a) (f • b) (fun i => f ∘ X i) := by
  constructor
  · rw [Finset.coe_image, Finset.coe_image, h.shape, Set.image_insert_eq, Set.image_insert_eq]
    rfl
  · exact h.joint.act hf hc
  · exact h.link.fix hf hc
  · have hh : Indisc L (M.dom ∪ ((f • (C ⊔ G.sup id) : Pack Ω) : Set Ω))
        (fun i => f ∘ X i) := Indisc.rotate h.tail hf
    rw [Pack.act_sup, hc.act, act_sup_finset] at hh
    rw [Finset.sup_image]
    exact @hh
  rw [Finset.coe_image, ← Pack.act_of, ← Pack.act_of]
  exact triangle_act hf hc h.face

theorem scene (h : Indisc L (M.dom ∪ (C : Set Ω)) X)
    (hp : M.Probe C p) (hs : ∀ i, Pack.of (X i) ∈ M.region C p)
    (hd : Direct (M.geom C) {Pack.of (X 0)} {Pack.of (X 1)}) :
    ∃ (G F : Finset (Pack Ω)) (a b : Pack Ω) (Y : ℕ → α → Ω), M.Scene C G F a b Y := by
  let P (i) := Pack.of (X i)
  have hi : Function.Injective P := direct_inj h (fun _ => rfl) hd
  obtain ⟨n, hn, hu⟩ := uniform (P := P) h (fun _ => rfl) hp hs hd
  let F := (Finset.range (n-2)).image fun i => P (i+2)
  have hF : (F : Set _) ⊆ Set.range P := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨_, rfl⟩
  have hc : F.card + 2 = n := by
    unfold F
    rw [Finset.card_image_of_injective _ (fun i j e =>
      Nat.add_right_cancel (hi e)), Finset.card_range]
    omega
  have hout (i) (he : i < 2 ∨ n ≤ i) : P i ∉ F := by
    intro hh
    obtain ⟨j, hj, hh⟩ := Finset.mem_image.mp hh
    have := Finset.mem_range.mp hj
    have := hi hh
    omega
  have h₀ := hout 0 (by omega)
  have h₁ := hout 1 (by omega)
  have hmem (i) : P i ∈ Set.range P := ⟨_, rfl⟩
  have h₂ := hu.pair hF hc (hmem 0) (hmem 1) (hi.ne (by decide)) h₀ h₁
  have ht := hu.triangle hF hc (hmem 0) (hmem 1) (hmem (n+0)) (hmem (n+1)) h₀ h₁
    (hout _ (by omega)) (hout _ (by omega)) (hi.ne (by decide)) (hi.ne (by omega))
    (hi.ne (by omega)) (hi.ne (by omega))
  refine ⟨insert (P 0) (insert (P 1) F), F, P 0, P 1, fun i => X (n+i),
    by rw [Finset.coe_insert, Finset.coe_insert], ?_, .step _ h, h.tail n ?_, ht⟩
  · rw [← indep_iff, Finset.coe_insert, Finset.coe_insert, ← Set.singleton_union]
    exact h₂.1.indep
  intro y hy
  obtain ⟨a, ha, hy⟩ := Pack.mem_sup_finset.mp hy
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact ⟨0, by omega, hy⟩
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact ⟨1, by omega, hy⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  have := Finset.mem_range.mp hj
  exact ⟨j+2, by omega, hy⟩

end Home

end

/-! ## Repeating a free tuple together with an arbitrary point

A single Ramsey extraction keeps the projection to the free tuples a
Morley sequence. The points in the second projection are then linked.
-/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a u : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {k : ℕ} {p v w : Pack Ω}

theorem Free.copies (h : M.Free p C) (a : Pack Ω) :
    ∃ g : ℕ → (Ω ≃[L] Ω), (∀ i, Fix (g i) M.dom) ∧ (∀ i, Fix (g i) C) ∧
      (∀ i j, M.Linked C (g i • a) (g j • a)) ∧
      ∀ (i : ℕ) (F : Finset ℕ), (∀ j ∈ F, j < i) →
        M.Free (g i • p) (C ⊔ F.sup (fun j => g j • p)) := by
  let v : ↥p → Ω := Subtype.val
  let u : ↥a → Ω := Subtype.val
  have hp : M.Free (Pack.of v) C := by rwa [show Pack.of v = p from Pack.of_val _]
  obtain ⟨P, eq⟩ := hp.inv.law
  have hp' := P.principal (eq.symm ▸ hp : M.Free (Pack.of P.pt) C)
  obtain ⟨X, hX⟩ := P.sequence C ℕ
  choose f hf hc he using fun i => M.move (hp'.same (hX.gen i))
  let x := Sum.elim P.pt u
  let Z (i : ℕ) := f i ∘ x
  obtain ⟨Y, w, hy⟩ := M.stretch C Z ℕ
  choose g hg hb eg using hy.single (x := x) (fun i => SameAt.move ((hf i).union (hc i)) x)
  refine ⟨g, hg, hb, ?_, ?_⟩
  · have eq' (i : ℕ) : g i • a = Pack.of (Y i ∘ Sum.inr) := by
      rw [← eg i]
      change g i • a = Pack.of (g i ∘ u)
      rw [← Pack.act_of, show Pack.of u = a from Pack.of_val _]
    intro i j
    rw [eq' i, eq' j]
    exact Linked.pair (Indisc.proj hy.indisc (@Sum.inr ↥p ↥a)) _ _
  have hx (i : ℕ) : Z i ∘ Sum.inl = X i := he i
  have hZ : Indisc L (M.dom ∪ (C : Set Ω)) (fun i => Z i ∘ Sum.inl) := by
    simp_rw [hx]; exact hX.indisc
  obtain ⟨k, hk, hk', ek⟩ := hy.row le_rfl Sum.inl hZ (strictMono_id (α := ℕ)) strictMono_id
  have hseq := hX.fix (hk.mono P.inside) (hk.union hk')
  have eq' (i : ℕ) : g i • p = Pack.of (k ∘ X i) := by
    have ee : k ∘ X i = Y i ∘ Sum.inl := by rw [← hx]; exact ek i
    rw [ee, ← eg i]
    change g i • p = Pack.of (g i ∘ P.pt)
    rw [eq, ← Pack.act_of, show Pack.of v = p from Pack.of_val _]
  intro i F hl
  simp_rw [eq']
  exact hseq.last _ _ hl

end Home

end

end
end VC
