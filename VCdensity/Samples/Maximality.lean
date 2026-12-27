module

public import VCdensity.Samples.Coding
public import VCdensity.Types.Replacement

/-! # Extracting a maximal family of ICT rows -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Replacing a positive power by an integer scale -/

section
variable {n : ℕ}

theorem scale {a : ℝ} (ha : 0 < a) (t : ℕ) :
    ∃ K : ℕ, ∀ B : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ g : ℕ, B ≤ g ∧ n ≤ g^K ∧ (g:ℝ)^t ≤ (n:ℝ)^a := by
  obtain ⟨c, hc⟩ := exists_nat_gt (t/a)
  have hc' : 0 < c := by exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ t/a) hc
  have he := (div_lt_iff₀ ha).mp hc
  refine ⟨2*c, fun B => ⟨(B+2)^c, fun n hn => ?_⟩⟩
  obtain ⟨g, hg, hm⟩ := greatest (P := fun j : ℕ => j^c ≤ n) ⟨B+2, hn⟩
    (n := n) (fun j h => (Nat.le_self_pow hc'.ne' _).trans h)
  have hp := hm (B+2) hn
  have hs : n < (g+1)^c := lt_of_not_ge (fun h => Nat.not_succ_le_self g (hm _ h))
  refine ⟨g, by omega, ?_, ?_⟩
  · rw [pow_mul]
    exact hs.le.trans (Nat.pow_le_pow_left (by nlinarith : g+1 ≤ g^2) _)
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  calc
    (g:ℝ)^t = (g:ℝ)^(t:ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (g:ℝ)^((c:ℝ)*a) := Real.rpow_le_rpow_of_exponent_le hg' he.le
    _ = ((g:ℝ)^c)^a := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hg) ha.le

end

/-! ## The initial family after parameter coding -/

section
variable {m n d k : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {l : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

variable {ψ : Scheme L m} {g B K : ℕ}

open scoped FinsetFamily

variable {H : Finset (Finset (Fin n))}

theorem shadow_pos (hs : (H : Set (Finset (Fin n))).Sized d) (hd : 0 < d)
    (hp : 0 < H.card) : 0 < (∂ H).card := by
  obtain ⟨u, hu⟩ := card_pos.mp hp
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < u.card by rwa [hs hu])
  exact card_pos.mpr ⟨_, erase_mem_shadow hu hi⟩

theorem start (N : T.ModelType.{0, 0, 0}) (b : Fin n → Fin k → N)
    (hs : (H : Set (Finset (Fin n))).Sized d)
    (hn : 1 < H.card) (hG : g * (∂ H).card ≤ H.card)
    (hh : n^d ≤ B^K)
    (hi : LinearIndependent ℝ (fun h : ↥H => fun x : Obj p N => column ℝ φ b h.val x.val))
    (hc : ∀ x : ↥H → Obj p N, (∃ i j, x i ≠ x j) → ∀ a : Fin k → N,
      ∃ z : ψ.ix → ↥H, ∀ j, ψ.check (x j) (x ∘ z) ↔ Holds φ (x j).val a)
    (l : ℕ) :
    ∃ D : Rack T p ψ Fin.elim0 (Fin d) l, D.Good ∧ D.Gain g ∧ D.Size B K := by
  have ht : 1 < Fintype.card ↥H := by simpa using hn
  let : Nontrivial ↥H := Fintype.one_lt_card_iff_nontrivial.mp ht
  obtain ⟨x, hx, h'⟩ := Minor.square hi
  obtain ⟨a, a', haa⟩ := exists_pair_ne ↥H
  choose z hz using fun i => hc x ⟨a, a', hx.ne haa⟩ (b i)
  let A (h : ↥H) (i : Fin d) := x ∘ z (Ordered.lab hs h i)
  let D : Rack T p ψ Fin.elim0 (Fin d) l :=
    ⟨N, ↥H, A, fun j => Fin.elim0 j, fun _ _ _ => 1⟩
  refine ⟨D, fun q => ?_, fun q i => ?_, ?_⟩
  · apply Minor.on_set (v := x) (fun _ j => Fin.elim0 j)
    convert h' using 1
    funext y w
    change 1 * (∏ i, bit (ψ.check (x w) (A y i))) = column ℝ φ b y.val (x w).val
    rw [one_mul, Ordered.col hs]
    exact prod_congr rfl fun i _ => congrArg bit (propext (hz _ _))
  · have he := Ordered.deletions hs i (f := D.proj q i) (by
      intro u v he
      refine Prod.ext (funext fun j => ?_) rfl
      change x ∘ z (omitAt i (Ordered.lab hs u) j) = x ∘ z (omitAt i (Ordered.lab hs v) j)
      rw [he])
    have hcard : Fintype.card D.V = H.card := by
      change Fintype.card ↥H = H.card
      simp
    rw [hcard]
    exact (Nat.mul_le_mul_left _ he).trans hG
  · change Fintype.card ↥H ≤ _
    rw [Fintype.card_coe]
    exact (Ordered.size hs).trans hh

end

/-! ## Choosing a maximal number of rows -/

section
variable {ι : Type} {m n k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {l t s : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g B K : ℕ}

open scoped FinsetFamily

theorem ManyProducts.available {a : ℝ} (h : ManyProducts T p φ (r+1) a)
    (ha : 0 < a) (hr : ¬Depth T p (r+1)) :
    ∃ ψ : Scheme L m, Available T p ψ (r+1) 0 := by
  obtain ⟨ψ, hc⟩ := coding hr φ
  refine ⟨ψ, Fin.elim0, Fin (r+1), inferInstance, by simp, fun t => ?_⟩
  obtain ⟨K, hK⟩ := scale ha t
  refine ⟨K*(r+1), fun l B => ?_⟩
  obtain ⟨n₀, h₀⟩ := hK (B+1)
  obtain ⟨n, hn₀, _, N, b, H, hs, hG, hi⟩ := h n₀
  obtain ⟨g, hg, hg', he⟩ := h₀ n hn₀
  have hgain : g^t * (∂ H).card < H.card := by
    have hh := (mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ (∂ H).card)).trans_lt hG
    exact_mod_cast hh
  have hpos := shadow_pos hs (by omega) (by omega)
  have hn := lt_of_le_of_lt (show 1 ≤ g^t * (∂ H).card by
    have : 0 < g := by omega
    exact Nat.mul_pos (pow_pos this _) hpos) hgain
  refine ⟨g, by omega, start N b hs hn hgain.le ?_ hi (hc N) l⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left hg' _

theorem Rich.depth [Fintype ι] (h : Rich T p ψ θ ι) : Depth T p s := by
  choose k f χ hχ using fun j => test_left_fin (θ j).body
  obtain ⟨K, hK⟩ := h 1
  refine ⟨k, χ, fun l => ?_⟩
  obtain ⟨g, _, D, hd, _, _⟩ := hK l 1
  refine ⟨D.N, fun i j => points Subtype.val (D.R i j) ∘ f i, fun q => ?_⟩
  obtain ⟨x, hx⟩ := hd.realized q
  exact ⟨x.val, x.property, fun i j => (hχ i D.N _ _).symm.trans (hx i j)⟩

structure Peak (T : L.Theory) (p : Set (L.Formula (Fin m))) (ψ : Scheme L m)
    (θ : Fin s → Scheme L m) (ι : Type) [Fintype ι] (r : ℕ) : Prop where
  total : s + Fintype.card ι = r+1
  rich : Rich T p ψ θ ι
  maximal : ¬Available T p ψ (r+1) (s+1)

theorem ManyProducts.peak {a : ℝ} (h : ManyProducts T p φ (r+1) a)
    (ha : 0 < a) (hr : ¬Depth T p (r+1)) :
    ∃ (ψ : Scheme L m) (s : ℕ) (θ : Fin s → Scheme L m) (ι : Type)
      (_ : Fintype ι) (_ : Nonempty ι), Peak T p ψ θ ι r := by
  obtain ⟨ψ, h₀⟩ := h.available ha hr
  obtain ⟨s, hs, hm⟩ := greatest (P := Available T p ψ (r+1)) (n := r+1)
    ⟨0, h₀⟩ (by rintro j ⟨_, _, _, he, _⟩; omega)
  obtain ⟨θ, ι, fi, he, hh⟩ := hs
  have hn : Nonempty ι := by
    apply Fintype.card_pos_iff.mp
    by_contra! hn
    have eq : s = r+1 := by omega
    exact hr (eq ▸ hh.depth)
  exact ⟨ψ, s, θ, ι, fi, hn, he, hh, fun he' => Nat.not_succ_le_self s (hm _ he')⟩

end

/-! ## Uniform obstructions to adding another row -/

section
variable {ι : Type} {m n r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {l t s : ℕ} {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g B K : ℕ}

namespace Rack

variable (D : Rack T p ψ θ ι l)

def narrow (b : Fin s → Fin n ↪ Fin l) : Rack T p ψ θ ι n :=
  ⟨D.N, D.V, D.A, fun i j => D.R i (b i j), fun q => D.Z (fun i => b i (q i))⟩

variable {D} [Fintype ι]

theorem Good.narrow (h : D.Good) (b : Fin s → Fin n ↪ Fin l) : (D.narrow b).Good := by
  intro q
  let q' : Choice s l := fun i => b i (q i)
  have hh (x : D.X) (hx : zone D.R q' x) : zone (D.narrow b).R q x :=
    fun i j => (hx i (b i j)).trans (b i).injective.eq_iff
  apply Minor.precomp (x := fun x : {x // zone D.R q' x} =>
    (⟨x.val, hh _ x.property⟩ : {x // zone (D.narrow b).R q x}))
  exact h q'

omit [Fintype ι] in
theorem Gain.down {g' : ℕ} (h : D.Gain g) (hg : g' ≤ g) : D.Gain g' :=
  fun q i => (Nat.mul_le_mul_right _ hg).trans (h q i)

end Rack

variable [Fintype ι]

theorem rich_of_one (h : ∃ K : ℕ, ∀ l B : ℕ, ∃ g : ℕ, B ≤ g ∧
    ∃ D : Rack T p ψ θ ι l, D.Good ∧ D.Gain g ∧ D.Size g K) :
    Rich T p ψ θ ι := by
  obtain ⟨K, hK⟩ := h
  intro t
  obtain ⟨j, hj⟩ := scale (by norm_num : (0:ℝ) < 1) t
  refine ⟨j*K, fun l B => ?_⟩
  obtain ⟨n₀, h₀⟩ := hj B
  obtain ⟨n, hn, D, hd, hg, hs⟩ := hK l n₀
  obtain ⟨g, hg', he, hp⟩ := h₀ n hn
  rw [Real.rpow_one] at hp
  refine ⟨g, hg', D, hd, hg.down (by exact_mod_cast hp), ?_⟩
  unfold Rack.Size
  rw [pow_mul]
  exact hs.trans (Nat.pow_le_pow_left he K)

theorem rest_card (i : ι) : Fintype.card (Rest i) + 1 = Fintype.card ι := by
  have h := Fintype.card_subtype_compl (fun j => j = i)
  have ht := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  simp only [Fintype.card_unique] at h
  change Fintype.card {j // ¬ j = i} + 1 = _
  omega

theorem Peak.forbid (h : Peak T p ψ θ ι r)
    (θ' : Fin (s+1) → Scheme L m) (K : ℕ) :
    ∃ l B : ℕ, 2 ≤ l ∧ ∀ (i : ι) (g : ℕ), B ≤ g →
      ∀ D : Rack T p ψ θ' (Rest i) l, D.Good → D.Gain g → ¬ D.Size g K := by
  have hx (i : ι) : ¬ Rich T p ψ θ' (Rest i) := by
    intro he
    exact h.maximal ⟨θ', Rest i, inferInstance, by
      have := rest_card i
      have := h.total
      omega, he⟩
  have hy (i : ι) := mt rich_of_one (hx i)
  have he (i : ι) : ∃ l B : ℕ, ∀ g : ℕ, B ≤ g →
      ∀ D : Rack T p ψ θ' (Rest i) l, D.Good → D.Gain g → ¬ D.Size g K := by
    by_contra! hh
    exact hy i ⟨K, hh⟩
  choose u v huv using he
  refine ⟨max 2 (univ.sup u), univ.sup v, le_max_left _ _, fun i g hg D hd hG hS => ?_⟩
  have hi : u i ≤ max 2 (univ.sup u) :=
    le_trans (le_sup (f := u) (mem_univ i)) (le_max_right _ _)
  let b := fun _ : Fin (s+1) => Fin.castLEEmb hi
  exact huv i g (le_trans (le_sup (mem_univ _)) hg) (D.narrow b) (hd.narrow b)
    (fun q => hG (fun j => b j (q j))) hS

end

/-! ## Moving one label into the completion and adding a row -/

section
variable {α ι : Type} {m n : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {l s : ℕ} {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g : ℕ}

namespace Rack
variable (D : Rack T p ψ θ ι l) (η : Scheme L m) (a : Fin l → η.ix → D.X) (i : ι) [Fintype α]
    [Nonempty α] (A : α → Rest i → ψ.ix → D.X) (u : Choice (s+1) l → α ↪ D.V)

def rowsPlus : Params (Fin.cons η θ) l D.X :=
  Fin.cases a D.R

theorem zone_plus (q : Choice (s+1) l) (x : D.X)
    (h : zone D.R (Fin.tail q) x) (h' : ∀ j, η.check x (a j) ↔ q 0 = j) :
    zone (D.rowsPlus η a) q x := by
  intro j
  cases j using Fin.cases with
  | zero => exact h'
  | succ j => exact h j

noncomputable def extend : Rack T p ψ (Fin.cons η θ) (Rest i) l :=
  ⟨D.N, α, A, D.rowsPlus η a, fun q z x =>
    D.Z (Fin.tail q) (u q z) x * bit (ψ.check x (D.A (u q z) i))⟩

variable {D i A u} (ha : ∀ q (z : α), omitAt i (D.A (u q z)) = A z)

include ha

theorem proj_extend (q : Choice (s+1) l) (j : Rest i) :
    countValues ((D.extend η a i A u).proj q j) ≤
      countValues (D.proj (Fin.tail q) j.val) := by
  apply countValues_mono (u q)
  intro x y he
  have h₁ : omitAt j.val (D.A (u q x)) = omitAt j.val (D.A (u q y)) :=
    congrArg Prod.fst he
  have h₂ : D.Z (Fin.tail q) (u q x) = D.Z (Fin.tail q) (u q y) :=
    congrArg Prod.snd he
  have h₃ : D.A (u q x) i = D.A (u q y) i := congrFun h₁ ⟨i, j.property.symm⟩
  apply Prod.ext
  · change omitAt j (A x) = omitAt j (A y)
    rw [← ha q x, ← ha q y]
    funext b
    exact congrFun h₁ ⟨b.val.val, fun h => b.property (Subtype.ext h)⟩
  funext w
  simp only [proj, extend, h₂, h₃]

variable [Fintype ι]

theorem col_extend (q : Choice (s+1) l) (z : α) (x : D.X) :
    (D.extend η a i A u).col q z x = D.col (Fin.tail q) (u q z) x := by
  simp only [col, extend]
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => bit (ψ.check x (D.A (u q z) j))) i,
    ← mul_assoc, ← ha q z]
  rfl

theorem good_extend (h : ∀ q, LinearIndependent ℝ (fun z : α =>
    fun x : {x // zone (D.rowsPlus η a) q x} => D.col (Fin.tail q) (u q z) x.val)) :
    (D.extend η a i A u).Good := by
  intro q
  change LinearIndependent ℝ (fun z : α => fun x : {x // zone (D.rowsPlus η a) q x} =>
    (D.extend η a i A u).col q z x.val)
  simp_rw [col_extend η a ha]
  exact h q

omit [Fintype ι] in
theorem gain_extend (hg : 0 < g) (h : D.Gain (g^(n+1)))
    (hs : Fintype.card D.V ≤ g^n * Fintype.card (α)) :
    (D.extend η a i A u).Gain g := by
  intro q j
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hg n)
  rw [← mul_assoc, ← pow_succ]
  exact (Nat.mul_le_mul_left _ (proj_extend η a ha q j)).trans
    ((h _ _).trans hs)

end Rack

end

/-! ## Square samples and their allocation to every finite test -/

section
variable {γ ι κ : Type} {m n : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {e l s : ℕ} {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m}

namespace Rack
variable [Fintype ι] {D : Rack T p ψ θ ι l}

structure Survey (D : Rack T p ψ θ ι l) where
  w : Choice s l → D.V → D.X
  inj : ∀ q, Function.Injective (w q)
  hit : ∀ q x, zone D.R q (w q x)
  lin : ∀ q, LinearIndependent ℝ fun z => D.col q z ∘ w q

theorem Good.survey (h : D.Good) : Nonempty D.Survey := by
  choose w hi hh hl using h.square
  exact ⟨w, hi, hh, hl⟩

structure Assignment (D : Rack T p ψ θ ι l) (c : D.X → γ) where
  part : Choice s l → D.V → γ
  lin : ∀ (q : Choice s l) (b : γ) {κ : Type} [Fintype κ] (u : κ ↪ D.V),
    (∀ j, part q (u j) = b) →
    LinearIndependent ℝ fun j (x : {x : D.X // zone D.R q x ∧ c x = b}) => D.col q (u j) x.val

theorem Survey.assign [Fintype γ] (S : D.Survey) (c : D.X → γ) :
    ∃ A : D.Assignment c, ∀ q, ∃ e : Equiv.Perm D.V, A.part q = c ∘ S.w q ∘ e := by
  choose e he using fun q => Minor.allocate (S.lin q) (c ∘ S.w q)
  refine ⟨⟨fun q => c ∘ S.w q ∘ e q, ?_⟩, fun q => ⟨_, rfl⟩⟩
  intro q b κ inst u hu
  apply Minor.on_set (v := fun a : {a // (c ∘ S.w q) a = b} => S.w q a.val)
    (fun a => ⟨S.hit q _, a.property⟩)
  exact he q b κ u hu

def Assignment.narrow {c : D.X → γ} (A : D.Assignment c) (b : Fin s → Fin n ↪ Fin l) :
    (D.narrow b).Assignment c where
  part q := A.part (fun i => b i (q i))
  lin := by
    intro q v κ inst u hu
    let q' : Choice s l := fun i => b i (q i)
    have hh (x : D.X) (hx : zone D.R q' x) : zone (D.narrow b).R q x :=
      fun i j => (hx i (b i j)).trans (b i).injective.eq_iff
    apply Minor.precomp (x := fun x : {x // zone D.R q' x ∧ c x = v} =>
      (⟨x.val, hh _ x.property.1, x.property.2⟩ :
        {x // zone (D.narrow b).R q x ∧ c x = v}))
    exact A.lin q' v u hu

end Rack

end

/-! ## Common vertex set for different allocations in each fiber -/

section
variable {α β ι : Type}

namespace Lift

variable {s : Finset α} {f : α → β}

theorem embedding (S : Finset α) (f : α → β) (P : α → Prop)
    (h : ∀ b, (bucket S f b).card ≤ (bucket (s.filter P) f b).card) :
    ∃ e : ↥S ↪ α, ∀ x, e x ∈ s ∧ f (e x) = f x.val ∧ P (e x) := by
  choose e he using fun b => Function.Embedding.exists_of_card_le_finset
    (show Fintype.card ↥(bucket S f b) ≤ (bucket (s.filter P) f b).card by
      rw [Fintype.card_coe]; exact h b)
  let g (x : ↥S) := e (f x.val) ⟨x.val, self_mem_fib _ x.property⟩
  have hg (x : ↥S) : g x ∈ bucket (s.filter P) f (f x.val) :=
    he _ ⟨_, rfl⟩
  have hf (x : ↥S) := (mem_bucket.mp (hg x)).2
  have hi : Function.Injective g := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hx'
    have hh : f x = f y := (hf _).symm.trans ((congrArg f hx').trans (hf _))
    change e (f x) ⟨x, _⟩ = e (f y) ⟨y, _⟩ at hx'
    have h' : ∀ h : x ∈ bucket S f (f x), e (f x) ⟨x, h⟩ = e (f y) ⟨y, self_mem_fib _ hy⟩ :=
      fun _ => hx'
    rw [hh] at h'
    exact Subtype.ext (congrArg (fun v : ↥(bucket S f (f y)) => v.val) ((e _).injective
      (h' (mem_bucket.mpr ⟨hx, hh⟩))))
  exact ⟨⟨g, hi⟩, fun x => ⟨(mem_filter.mp (mem_bucket.mp (hg x)).1).1, hf x,
    (mem_filter.mp (mem_bucket.mp (hg x)).1).2⟩⟩

/-- Choosing the smallest allocation separately on each projection
removes all need to make the numbers of completions equal. -/
theorem common [Fintype ι] [Nonempty ι] (f : α → β) (P : ι → α → Prop) {S : Finset α}
    (hS : S ⊆ s) {η : ℝ} (hη : 0 < η)
    (h : ∀ x ∈ S, ∀ i, η * (fib s f x).card ≤ ((fib s f x).filter (P i)).card) :
    ∃ T : Finset α, T ⊆ s ∧ η * S.card ≤ T.card ∧ ∀ i, ∃ e : ↥T ↪ α,
      ∀ x, e x ∈ s ∧ f (e x) = f x.val ∧ P i (e x) := by
  choose j _ hj using fun b => exists_min_image (univ : Finset ι)
    (fun i => (bucket (s.filter (P i)) f b).card) univ_nonempty
  let T := s.filter fun x => P (j (f x)) x
  have he (b) : bucket T f b = bucket (s.filter (P (j b))) f b := by
    ext x
    by_cases hx : f x = b <;> simp [T, hx]
  have hT : T ⊆ s := filter_subset _ _
  refine ⟨T, hT, ?_, fun i => embedding _ f _ fun b => by rw [he]; exact hj b i (mem_univ i)⟩
  · rw [← card_by_of_subset f hS, ← card_by_of_subset f hT, Nat.cast_sum, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [he]
    rcases (bucket S f b).eq_empty_or_nonempty with hh|⟨x, hx⟩
    · simp [hh]
    obtain ⟨hx', rfl⟩ := mem_bucket.mp hx
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (bucket_mono hS f _)))
      hη.le).trans ?_
    simpa only [filter_bucket, fib] using h x hx' (j (f x))
end Lift

end

/-! ## Installing a row from eligible cells -/

section
variable {α β γ ι : Type} {m : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {l s : ℕ} {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g B K : ℕ}

def Eligible [Fintype α] (f : α → β) (c : α → γ) (δ : ℝ) (x : α) (b : γ) : Prop :=
  δ * (fib univ f x).card ≤ ((fib univ f x).filter fun z => c z = b).card

namespace Rack

variable [Fintype ι] {D : Rack T p ψ θ ι l} {c : D.X → γ} {δ : ℝ}

def drop (D : Rack T p ψ θ ι l) (i : ι) (x : D.V) := omitAt i (D.A x)

/-- All the old labels except `i` are recovered exactly. The chosen
column may depend on the entire new choice. -/
theorem Assignment.install (A : D.Assignment c) (i : ι) (η : Scheme L m)
    (a : Fin l → η.ix → D.X) (z : Fin l → γ)
    (hz : ∀ j x, c x = z j → ∀ j', η.check x (a j') ↔ j = j')
    {S : Finset D.V} (he : ∀ x ∈ S, ∀ q j, Eligible (D.drop i) (A.part q) δ x (z j))
    (hl : 0 < l) (hδ : 0 < δ) (hg : 0 < g)
    (hS : (Fintype.card D.V:ℝ) ≤ g * (δ * S.card))
    (hG : D.Gain (g^2)) (hK : D.Size g K) :
    ∃ D' : Rack T p ψ (Fin.cons η θ) (Rest i) l, D'.Good ∧ D'.Gain g ∧ D'.Size g K := by
  let : NeZero l := ⟨hl.ne'⟩
  let P (q : Choice (s+1) l) (x : D.V) := A.part (Fin.tail q) x = z (q 0)
  obtain ⟨W, _, hw, h⟩ := Lift.common (D.drop i) P (subset_univ S) hδ
    (fun x hx q => he x hx (Fin.tail q) (q 0))
  choose u hu using h
  have hw' : Fintype.card D.V ≤ g^1 * Fintype.card ↥W := by
    have := hS.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
    rw [pow_one, Fintype.card_coe]
    exact_mod_cast this
  let : Nonempty ↥W := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le Fintype.card_pos hw'))
  let B (w : ↥W) := D.drop i w.val
  have ha : ∀ q (w : ↥W), omitAt i (D.A (u q w)) = B w := fun q w => (hu q w).2.1
  refine ⟨D.extend η a i B u, good_extend η a ha ?_, gain_extend η a ha hg hG hw', ?_⟩
  · intro q
    let b := z (q 0)
    let f (x : {x // zone D.R (Fin.tail q) x ∧ c x = b}) :
        {x // zone (D.rowsPlus η a) q x} :=
      ⟨x.val, D.zone_plus η a q x.val x.property.1 (hz _ _ x.property.2)⟩
    apply Minor.precomp (x := f)
    exact A.lin _ b (u q) (fun w => (hu q w).2.2)
  change Fintype.card ↥W ≤ g^K
  rw [Fintype.card_coe]
  exact W.card_le_univ.trans hK

end Rack

end

end
end VC
