module

public import VCdensity.Types.Cuts

/-! # Ordered words and limits of blocks -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Countable ordered words

Only the order of entries matters, so the index order is packaged
with the entries. Concatenation is controlled by one product rule.
-/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω}

def cat {I J : Type} (X : I → α → Ω) (Y : J → α → Ω) (i : I ⊕ₗ J) : α → Ω :=
  Sum.elim X Y (ofLex i)

theorem strict_cat {I J K : Type} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    {x : I → K} {y : J → K} (hx : StrictMono x) (hy : StrictMono y)
    (h : ∀ i j, x i < y j) :
    StrictMono (fun i : I ⊕ₗ J => Sum.elim x y (ofLex i)) := by
  intro i j hij
  cases hij with
  | inl h => exact hx h
  | inr h => exact hy h
  | sep i j => exact h _ _

theorem arr_cat {I J : Type} [Countable I] [Countable J] [Countable α]
    (X : I → α → Ω) (Y : J → α → Ω) : arr (cat X Y) = arr X ⊔ arr Y := by
  apply SetLike.ext
  intro z
  rw [Pack.mem_sup, mem_arr, mem_arr, mem_arr]
  constructor
  · rintro ⟨i, k, rfl⟩
    rcases toLex.surjective i with ⟨j|j, rfl⟩
    · exact .inl ⟨j, k, rfl⟩
    exact .inr ⟨j, k, rfl⟩
  rintro (⟨i, k, rfl⟩|⟨i, k, rfl⟩)
  · exact ⟨toLex (.inl i), k, rfl⟩
  exact ⟨toLex (.inr i), k, rfl⟩

structure Run (Ω α : Type) where
  I : Type
  [order : LinearOrder I]
  [small : Countable I]
  val : I → α → Ω

attribute [instance] Run.order Run.small

namespace Run

def word {I : Type} [LinearOrder I] [Countable I] (X : I → α → Ω) : Run Ω α := ⟨I, X⟩

def empty : Run Ω α := word (fun i : Fin 0 => i.elim0)
def one (x : α → Ω) : Run Ω α := word (fun _ : Unit => x)

instance : Append (Run Ω α) where
  append U V := word (cat U.val V.val)

instance : SMul (Ω ≃[L] Ω) (Run Ω α) where
  smul f X := word (fun i => f ∘ X.val i)

variable {U V W : Run Ω α} [Countable α]

def pts (X : Run Ω α) : Pack Ω := arr X.val

@[simp] theorem pts_word {I : Type} [LinearOrder I] [Countable I] (X : I → α → Ω) :
    (word X).pts = arr X := rfl

@[simp] theorem pts_append (X Y : Run Ω α) : (X ++ Y).pts = X.pts ⊔ Y.pts :=
  arr_cat _ _

@[simp] theorem pts_empty : (empty : Run Ω α).pts = ⊥ := by
  apply bot_unique
  exact arr_le (fun i : Fin 0 => i.elim0)

@[simp] theorem pts_one (x : α → Ω) : (one x).pts = Pack.of x :=
  le_antisymm (arr_le fun _ => le_rfl) (le_arr (fun _ : Unit => x) ())

@[simp] theorem pts_act (f : Ω ≃[L] Ω) (X : Run Ω α) : (f • X).pts = f • X.pts :=
  (arr_act _ _).symm

omit [Countable α] in
@[simp] theorem act_append (f : Ω ≃[L] Ω) (X Y : Run Ω α) :
    f • (X ++ Y) = f • X ++ f • Y := by
  change word (fun i => f ∘ cat X.val Y.val i) = word (cat (fun i => f ∘ X.val i)
    (fun i => f ∘ Y.val i))
  congr 1
  funext i
  rcases toLex.surjective i with ⟨j|j, rfl⟩ <;> rfl

omit [Countable α] in
@[simp] theorem act_one (f : Ω ≃[L] Ω) (x : α → Ω) : f • one x = one (f ∘ x) := rfl

omit [Countable α] in
@[simp] theorem act_symm (f : Ω ≃[L] Ω) (X : Run Ω α) : f.symm • (f • X) = X := by
  change word (fun i => f.symm ∘ (f ∘ X.val i)) = word X.val
  congr 1
  funext i j
  exact f.symm_apply_apply _

theorem fix (h : Fix f U.pts) : f • U = U := by
  change word (fun i => f ∘ U.val i) = word U.val
  congr 1
  exact funext fun i => funext fun j => h _ ⟨(i, j), rfl⟩

end Run

namespace Home.Law
open Run

variable {M : Home L Ω} [Countable α] {P : Law M α} {U V W : Run Ω α} {x : α → Ω} {A B : Pack Ω}

def Read (P : Law M α) (A : Pack Ω) (X : Run Ω α) := P.Seq A X.val

theorem Read.mono (h : P.Read A U) (hb : B ≤ A) : P.Read B U :=
  Seq.mono h hb

theorem Read.act (h : P.Read A U) (hf : Fix f P.base) : P.Read (f • A) (f • U) :=
  Seq.act h hf

theorem Read.fix (h : P.Read A U) (hf : Fix f P.base) (hg : Fix f A) :
    P.Read A (f • U) := Seq.fix h hf hg

@[simp] theorem read_word {I : Type} [LinearOrder I] [Countable I] {X : I → α → Ω} :
    P.Read A (word X) ↔ P.Seq A X := Iff.rfl

@[simp] theorem read_empty : P.Read A empty := fun i : Fin 0 => i.elim0

@[simp] theorem read_one : P.Read A (one x) ↔ P.Gen A x := by
  refine ⟨fun h => Seq.gen h (), fun h i => h.mono ?_⟩
  rintro z (hz|hz)
  · exact hz
  obtain ⟨j, hj, _⟩ := mem_prev.mp hz
  exact (lt_irrefl _ (Subsingleton.elim (α := Unit) j i ▸ hj : i < i)).elim

@[simp] theorem read_append : P.Read A (U ++ V) ↔ P.Read A U ∧ P.Read (A ⊔ U.pts) V := by
  have hl (i : U.I) : prev (cat U.val V.val) (toLex (.inl i)) = prev U.val i := by
    ext z
    rw [mem_prev, mem_prev]
    constructor
    · rintro ⟨j, hj, k, rfl⟩
      cases hj with
      | inl h => exact ⟨_, h, k, rfl⟩
    rintro ⟨j, hj, k, rfl⟩
    exact ⟨toLex (.inl j), .inl hj, k, rfl⟩
  have hr (i : V.I) : prev (cat U.val V.val) (toLex (.inr i)) =
      (U.pts : Set Ω) ∪ prev V.val i := by
    ext z
    rw [mem_prev, Set.mem_union, SetLike.mem_coe, pts, mem_arr, mem_prev]
    constructor
    · rintro ⟨j, hj, k, rfl⟩
      cases hj with
      | inr h => exact .inr ⟨_, h, k, rfl⟩
      | sep j i => exact .inl ⟨j, k, rfl⟩
    rintro (⟨j, k, rfl⟩|⟨j, hj, k, rfl⟩)
    · exact ⟨toLex (.inl j), .sep j i, k, rfl⟩
    exact ⟨toLex (.inr j), .inr hj, k, rfl⟩
  change P.Seq A (cat U.val V.val) ↔ _
  constructor
  · intro h
    constructor
    · intro i
      have h' := h (toLex (.inl i))
      rw [hl] at h'; exact h'
    intro i
    have h' := h (toLex (.inr i))
    rw [hr, ← Set.union_assoc, ← Pack.coe_sup] at h'
    exact h'
  rintro ⟨h₁, h₂⟩ i
  rcases toLex.surjective i with ⟨j|j, rfl⟩
  · rw [hl]; exact h₁ j
  rw [hr, ← Set.union_assoc, ← Pack.coe_sup]
  exact h₂ j

theorem Read.cat (h : P.Read A U) (g : P.Read (A ⊔ U.pts) V) : P.Read A (U ++ V) :=
  read_append.mpr ⟨h, g⟩

theorem Read.left (h : P.Read A (U ++ V)) : P.Read A U := (read_append.mp h).1
theorem Read.right (h : P.Read A (U ++ V)) : P.Read (A ⊔ U.pts) V := (read_append.mp h).2
theorem Read.tail (h : P.Read A (U ++ V)) : P.Read A V := h.right.mono le_sup_left

theorem Read.assoc (h : P.Read A (U ++ V ++ W)) : P.Read A (U ++ (V ++ W)) :=
  h.left.left.cat (h.left.right.cat (by rw [sup_assoc, ← pts_append]; exact h.right))

theorem Read.unassoc (h : P.Read A (U ++ (V ++ W))) : P.Read A (U ++ V ++ W) :=
  (h.left.cat h.right.left).cat (by rw [pts_append, ← sup_assoc]; exact h.right.right)

theorem Read.move {I : Type} [LinearOrder I] [Countable I]
    {X Y : I → α → Ω} (h : P.Read A (word X)) (h' : P.Read A (word Y)) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ f • word X = word Y := by
  obtain ⟨f, hf, he⟩ := M.move_small (Seq.same h h')
  refine ⟨f, hf, ?_⟩
  change word (fun i => f ∘ X i) = word Y
  congr 1
  exact funext fun i => funext fun j => congrFun he (i, j)

theorem read (P : Law M α) (A : Pack Ω) (I : Type) [LinearOrder I] [Countable I] :
    ∃ X : I → α → Ω, P.Read A (word X) := by
  obtain ⟨X, hX⟩ := P.sequence A I
  exact ⟨X, hX.mono Set.subset_union_right⟩

end Home.Law

end

/-! ## Ordered blocks and tails -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a d : Pack Ω}

variable {I J K : Type} [LinearOrder I] [LinearOrder J] [LinearOrder K] [Countable I] [Countable J]
    [Countable K] [Countable α]

namespace Run

def flat (X : I → K → α → Ω) (i : I ×ₗ K) := X (ofLex i).1 (ofLex i).2

def stream (X : I → K → α → Ω) : Run Ω α := word (flat X)

omit [Countable I] [Countable J] [Countable K] in
theorem strict_blocks {e : J → I} (he : StrictMono e) :
    StrictMono (fun i : J ×ₗ K => toLex (e (ofLex i).1, (ofLex i).2)) := by
  intro x y h
  rw [Prod.Lex.lt_iff] at h ⊢
  rcases h with h|⟨h, h'⟩
  · exact Or.inl (he h)
  exact Or.inr ⟨congrArg e h, h'⟩

omit [Countable I] [Countable K] in
theorem strict_fiber (i : I) : StrictMono (fun k : K => toLex (i, k)) :=
  fun _ _ h => Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩)

theorem block_le (X : I → K → α → Ω) (i : I) : arr (X i) ≤ (stream X).pts :=
  arr_le fun j => le_arr (flat X) (toLex (i, j))

theorem stream_le {X : I → K → α → Ω} (h : ∀ i, arr (X i) ≤ a) : (stream X).pts ≤ a :=
  arr_le fun j => (le_arr _ (ofLex j).2).trans (h _)

theorem stream_comp_le (X : I → K → α → Ω) (e : J → I) : (stream (X ∘ e)).pts ≤ (stream X).pts :=
  stream_le fun i => block_le X (e i)

theorem one_stream_le (X : I → α → Ω) :
    (stream (fun i (_ : Unit) => X i)).pts ≤ arr X :=
  stream_le fun i => arr_le fun _ => le_arr X i

theorem pts_uncurry (X : I → K → α → Ω) :
    arr (fun i => Function.uncurry (X i)) = (stream X).pts := by
  apply le_antisymm
  · exact arr_le fun i => block_le X i
  exact stream_le fun i => le_arr (fun i => Function.uncurry (X i)) i

end Run

namespace Home.Law
open Run
variable {M : Home L Ω} {P : Law M α} {A : Pack Ω}

theorem Read.block {X : I → K → α → Ω} (h : P.Read A (stream X)) (i : I) :
    P.Read A (word (X i)) := by
  have h' : P.Seq A (flat X) := h
  exact h'.comp (strict_fiber i)

theorem Read.stream_comp {X : I → K → α → Ω} (h : P.Read A (stream X))
    {e : J → I} (he : StrictMono e) : P.Read A (stream (X ∘ e)) := by
  have h' : P.Seq A (flat X) := h
  exact h'.comp (strict_blocks (K := K) he)

theorem Read.singles {X : I → α → Ω} (h : P.Read A (word X)) :
    P.Read A (stream (fun i (_ : Unit) => X i)) := by
  have he : StrictMono (fun i : I ×ₗ Unit => (ofLex i).1) := by
    intro x y hxy
    exact (Prod.Lex.lt_iff.mp hxy).resolve_right
      (fun h => (lt_irrefl _ (Subsingleton.elim (ofLex x).2 (ofLex y).2 ▸ h.2 :
        (ofLex y).2 < (ofLex y).2)))
  exact (read_word.mp h).comp he

theorem Read.stream_next {X : ℕ → K → α → Ω} (h : P.Read A (stream X)) :
    P.Read A (word (X 0) ++ stream (X ∘ Nat.succ)) := by
  let v : K → ℕ ×ₗ K := fun i => toLex (0, i)
  let w : (ℕ ×ₗ K) → ℕ ×ₗ K := fun i => toLex ((ofLex i).1.succ, (ofLex i).2)
  have hw : StrictMono w := strict_blocks (K := K) (e := Nat.succ) (fun _ _ => Nat.succ_lt_succ)
  have he := strict_cat (strict_fiber (K := K) (0 : ℕ)) hw
    (fun i j => Prod.Lex.lt_iff.mpr (Or.inl (Nat.zero_lt_succ _)))
  let e (j : K ⊕ₗ (ℕ ×ₗ K)) := Sum.elim v w (ofLex j)
  have eq : flat X ∘ e = VC.cat (X 0) (flat (X ∘ Nat.succ)) := by
    funext i
    rcases toLex.surjective i with ⟨j|j, rfl⟩ <;> rfl
  have h' := Seq.comp (X := flat X) h (e := e) he
  rw [eq] at h'
  exact h'

theorem Read.stream_map {X : I → K → α → Ω} (h : P.Read A (stream X)) (e d : J → I)
    (he : StrictMono e) (hd : StrictMono d) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ ∀ i, f ∘ Function.uncurry (X (e i)) = Function.uncurry (X (d i)) := by
  obtain ⟨f, hf, eg⟩ := M.move_small (Seq.same (X := flat (X ∘ e)) (Y := flat (X ∘ d)) (h.stream_comp he) (h.stream_comp hd))
  exact ⟨f, hf, fun i => funext fun j => congrFun eg (toLex (i, j.1), j.2)⟩

end Home.Law

end

/-! ## A limit of whole blocks inside the base model -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a c d t : Pack Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {X Y : Run Ω α} {A F : Pack Ω} {n : ℕ}

variable {K : Type} [LinearOrder K] [Countable K]

theorem tail_pick {H : ℕ → Prop} (h : ∀ᶠ i in tailU, H i) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ i, H (e i) := by
  choose a ha hb using fun n => ((tailU_ge n).and h).exists
  let e : ℕ → ℕ := Nat.rec (a 0) fun _ j => a (j+1)
  exact ⟨e, strictMono_nat_of_lt_succ (fun i => ha (e i+1)), fun i => by
    cases i with
    | zero => exact hb 0
    | succ i => exact hb (e i+1)⟩

theorem Read.limit_eq {X : ℕ → K → α → Ω} (h : P.Read A (stream X))
    {p : K × α → Ω}
    (hl : LimOver L A tailU (fun i => Function.uncurry (X i)) p) :
    SameAt L A (Function.uncurry (X 0)) p := by
  apply Same.swap
  apply TypeLimit.eq (TypeLimit.const _) hl
  exact Eventually.of_forall fun i => Same.swap
    (Seq.same (read_word.mp (h.block 0)) (read_word.mp (h.block i)))

theorem Read.limit_tame {X : ℕ → K → α → Ω} (h : P.Read A (stream X))
    (ht : Tame L (Pack.of P.pt)) {p : K × α → Ω}
    (hl : LimOver L A tailU (fun i => Function.uncurry (X i)) p) :
    Tame L (Pack.of p) := by
  obtain ⟨f, _, he⟩ := M.move_small (h.limit_eq hl)
  rw [← he, ← Pack.act_of]
  exact ((read_word.mp (h.block 0)).tame ht).act f

variable [Nonempty Ω] [Countable L.Symbols]

theorem internal (ha : P.base ≤ A) (hi : M.In A)
    (ht : Tame L (Pack.of P.pt)) (hd : M.Distant (Pack.of P.pt) t)
    (J : Type) [LinearOrder J] [Countable J] :
    ∃ Y : J → α → Ω, P.Seq (A ⊔ t : Pack Ω) Y ∧ M.In (arr Y) := by
  obtain ⟨Y, hY⟩ := P.sequence t J
  obtain ⟨f, hf, hft, he⟩ := (hY.distant ht hd).co hY.free A hi
  refine ⟨fun i => f ∘ Y i, ?_, ?_⟩
  · exact (hY.mono (hi.over t |>.sup (M.over t))).fix (hf.le ha) (hf.sup hft)
  rw [← arr_act]
  exact he

theorem cut_block (ha : P.base ≤ A) (hi : M.In A)
    (ht : Tame L (Pack.of P.pt)) (hd : M.Distant (Pack.of P.pt) t)
    (ht' : Tame L F) (K : Type) [LinearOrder K] [Countable K] :
    ∃ (X : ℕ → K → α → Ω) (p : K × α → Ω),
      P.Read (A ⊔ t) (stream X) ∧ M.In (stream X).pts ∧
      LimOver L M.dom tailU (fun i => Function.uncurry (X i)) p ∧
      M.Distant (Pack.of p) F := by
  obtain ⟨Y, hY, hI⟩ := internal ha hi ht hd (ℚ ×ₗ K)
  let Z (i : ℚ) (j : K) := Y (toLex (i, j))
  have hz : P.Read (A ⊔ t) (stream Z) := hY
  have hZ : M.In (stream Z).pts := hI
  have hb : M.In (arr (fun i => Function.uncurry (Z i))) := by
    rw [pts_uncurry]; exact hZ
  obtain ⟨c, p, hp, hp'⟩ := fresh_cut hb
    (fun i => (read_word.mp (hz.block i)).tame ht)
    (fun e d he hd => by
      obtain ⟨f, _, h⟩ := hz.stream_map e d he hd
      exact ⟨f, h⟩) ht'
  exact ⟨Z ∘ Cut.seq c, p, hz.stream_comp (Cut.strict _),
    hZ.mono (stream_comp_le Z _), hp, hp'⟩

end Home.Law

end

/-! ## Shifts inside a word

In a marked word we keep an entire infinite row at each mark.
Elasticity asks for simultaneous shifts which take the word into its
own set of entries. Thus the shifts extend across additional words.
-/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {U V : Run Ω α} {x y : α → Ω} {A D F : Pack Ω}
    {m k r : ℕ}

theorem Read.hold (h : P.Read A U)
    (hf : Fix f P.base) (hs : f • A ≤ A) :
    ∃ g : Ω ≃[L] Ω, Fix g U.pts ∧ Set.EqOn g f (A : Set Ω) := by
  have h₁ := h.act hf
  have h₂ := h.mono hs
  obtain ⟨l, hl, he⟩ := M.move_small (Seq.same h₁ h₂)
  refine ⟨l.comp f, ?_, hl.act_comp⟩
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact congrFun he (i, j)

/-- A system of rows in a word which can be shifted over any base
over which the word is a Morley sequence. -/
structure Elastic (P : Law M α) (U : Run Ω α) (F : Pack Ω)
    {ι : Type} (Z : ι → ℕ → α → Ω) : Prop where
  fixed : F ≤ U.pts
  rows : ∀ i, arr (Z i) ≤ U.pts
  shift : ∀ {D : Pack Ω}, P.base ≤ D → P.Read D U →
    ∀ e : ι → ℕ → ℕ, (∀ i, StrictMono (e i)) →
    ∃ f : Ω ≃[L] Ω, Fix f D ∧ Fix f F ∧ f • U.pts ≤ U.pts ∧
      ∀ i j, f ∘ Z i j = Z i (e i j)

namespace Elastic
variable {Z : ι → ℕ → α → Ω}

theorem act (h : P.Elastic U F Z) (hf : Fix f P.base) :
    P.Elastic (f • U) (f • F) (fun i j => f ∘ Z i j) where
  fixed := by rw [pts_act]; exact Pack.act_le h.fixed _
  rows i := by rw [pts_act, ← arr_act]; exact Pack.act_le (h.rows i) _
  shift := by
    intro D hd hU e he
    have hD := Pack.act_le hd f.symm
    rw [hf.symm.act] at hD
    have h' := hU.act hf.symm
    rw [Run.act_symm] at h'
    obtain ⟨k, hk, hk', hl, hh⟩ := h.shift hD h' e he
    refine ⟨_, ?_, hk'.conj f, ?_, ?_⟩
    · simpa only [Pack.symm_act] using hk.conj f
    · rw [pts_act, Pack.act_trans, Pack.act_trans, Pack.act_symm]
      exact Pack.act_le hl f
    intro i j
    funext l
    simp only [Function.comp_apply, Language.Equiv.comp_apply,
      Language.Equiv.symm_apply_apply]
    exact congrArg f (congrFun (hh i j) l)

theorem tail_shift (h : P.Elastic U F Z) (ha : P.base ≤ A) (hu : P.Read A U)
    (hv : P.Read (A ⊔ U.pts) V) (e : ι → ℕ → ℕ) (he : ∀ i, StrictMono (e i)) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ Fix f F ∧ Fix f V.pts ∧ f • U.pts ≤ U.pts ∧
      ∀ i j, f ∘ Z i j = Z i (e i j) := by
  obtain ⟨f, hf, hg, hs, hh⟩ := h.shift ha hu e he
  obtain ⟨g, hg', eg⟩ := hv.hold (hf.le ha)
    (by rw [Pack.act_sup, hf.act]; exact sup_le_sup le_rfl hs)
  have eq : Set.EqOn g f (U.pts : Set Ω) := fun x hx =>
    eg (show x ∈ A ⊔ U.pts from .inr hx)
  refine ⟨g, fun x hx => (eg (show x ∈ A ⊔ U.pts from .inl hx)).trans (hf _ hx),
    fun x hx => (eq (h.fixed hx)).trans (hg _ hx), hg', by rw [Fix.agree eq]; exact hs, ?_⟩
  intro i j
  funext l
  exact (eq (h.rows i ⟨(j, l), rfl⟩)).trans (congrFun (hh i j) l)

theorem append (h : P.Elastic U F Z) (V : Run Ω α) :
    P.Elastic (U ++ V) (F ⊔ V.pts) Z where
  fixed := by rw [pts_append]; exact sup_le_sup h.fixed le_rfl
  rows i := by rw [pts_append]; exact (h.rows _).trans le_sup_left
  shift := by
    intro A ha hU e he
    obtain ⟨f, hf, hg, hv, hs, hh⟩ := h.tail_shift ha hU.left hU.right e he
    refine ⟨f, hf, hg.sup hv, ?_, hh⟩
    rw [pts_append, Pack.act_sup, hv.act]
    exact sup_le_sup hs le_rfl

theorem new_row {Z : Fin m → ℕ → α → Ω} (h : P.Elastic U F Z) (R : ℕ → α → Ω) :
    P.Elastic (U ++ word R) F (Fin.cons R Z : Fin (m+1) → ℕ → α → Ω) where
  fixed := by rw [pts_append]; exact h.fixed.trans le_sup_left
  rows i := by
    rw [pts_append, pts_word]
    cases i using Fin.cases with
    | zero => exact le_sup_right
    | succ j => rw [Fin.cons_succ]; exact (h.rows j).trans le_sup_left
  shift := by
    intro A ha hU e he
    obtain ⟨f, hf, hg, hv, hs, hh⟩ :=
      h.tail_shift ha hU.left hU.right (fun i => e i.succ) (fun i => he i.succ)
    have hR := read_word.mp hU.right
    obtain ⟨k, hk, ek⟩ := M.move_small (hR.same (hR.comp (he 0)))
    have hk₀ := hk.le le_sup_left
    have hk₁ := hk.le le_sup_right
    have hk₂ : ∀ j, k ∘ R j = R (e 0 j) := fun j => funext fun i => congrFun ek (j, i)
    have hr : k • arr R ≤ arr R := by
      rw [arr_act]
      exact arr_le fun i => by rw [hk₂]; exact le_arr _ _
    refine ⟨k.comp f, hf.trans hk₀, hg.trans (hk₁.le h.fixed), ?_, ?_⟩
    · rw [pts_append, Pack.act_trans, Pack.act_sup, hv.act, Pack.act_sup, pts_word]
      have h₁ := Pack.act_le hs k
      rw [hk₁.act] at h₁
      exact sup_le_sup h₁ hr
    intro i j
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero]
      funext l
      exact (congrArg k (hv _ ⟨(j, l), rfl⟩)).trans (congrFun (hk₂ j) l)
    | succ i =>
      rw [Fin.cons_succ]
      funext l
      exact (congrArg k (congrFun (hh i j) l)).trans
        (hk₁ _ (h.rows i ⟨(e i.succ j, l), rfl⟩))

end Elastic

def Marked (P : Law M α) (A : Pack Ω) (U : Run Ω α) (y : α → Ω) (m : ℕ) : Prop :=
  ∃ (F : Pack Ω) (Z : Fin m → ℕ → α → Ω), P.Elastic U F Z ∧
    ∀ i, Broken L ((A ⊔ F : Pack Ω) : Set Ω) (Pack.of y) (Z i 0) (Z i 1)

theorem Marked.zero (P : Law M α) (A : Pack Ω) (U : Run Ω α) (y : α → Ω) :
    P.Marked A U y 0 := by
  refine ⟨U.pts, fun i => i.elim0, ⟨le_rfl, fun i => i.elim0, ?_⟩, fun i => i.elim0⟩
  exact fun _ _ _ _ => ⟨_, Fix.refl L _, Fix.refl L _, (Pack.act_refl _).le, fun i => i.elim0⟩

theorem Marked.bound [Nonempty Ω] (h : P.Marked A U y m) (ha : P.base ≤ A)
    (hu : P.Read A U) (hy : Low L r (Pack.of y)) : m ≤ r := by
  obtain ⟨F, Z, he, hb⟩ := h
  have hr : Rows L ((A ⊔ F : Pack Ω) : Set Ω) Z := by
    intro e he'
    obtain ⟨g, hg, hg', _, hh⟩ := he.shift ha hu e he'
    exact ⟨g, hg.sup hg', hh⟩
  simpa using hr.bound hy hb

theorem Marked.act (h : P.Marked A U y m) (ha : P.base ≤ A) (hf : Fix f A) :
    P.Marked A (f • U) (f ∘ y) m := by
  obtain ⟨F, Z, he, hb⟩ := h
  refine ⟨_, _, he.act (hf.le ha), ?_⟩
  intro i h'
  have hh : SameAt L ((A ⊔ f • F ⊔ Pack.of (f ∘ y) : Pack Ω) : Set Ω)
      (f ∘ Z i 0) (f ∘ Z i 1) := h'
  obtain ⟨g, hg, eg⟩ := M.move_small hh
  have he' := hg.conj f.symm
  rw [← Pack.act_of, Pack.act_sup, Pack.act_sup, hf.symm.act,
    Pack.act_symm, Pack.act_symm] at he'
  apply hb i
  have eq : (f.symm.comp (g.comp f)) ∘ Z i 0 = Z i 1 := by
    funext j
    exact (congrArg f.symm (congrFun eg j)).trans (f.symm_apply_apply _)
  rw [← eq]
  exact SameAt.move he' _

end Home.Law

end

end
end VC
