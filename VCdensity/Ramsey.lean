module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Fintype.Pi

/-! Finite and infinite Ramsey theorems for increasing tuples.

Adapted from NIPOrders/Ramsey.lean in *Independent cuts and linear orders*
under Apache 2.0. Namespace changed, simultaneous version omitted. -/

namespace VC
public section
open Filter

private theorem finite_range_eventually_eq {C : Type*} [Finite C] (f : ℕ → C) :
    ∃ c, ∀ᶠ n in (hyperfilter ℕ).toFilter, f n = c := by
  apply Ultrafilter.eventually_exists_iff.mp
  exact .of_forall (fun n => ⟨f n, rfl⟩)

private theorem eventually_larger (n : ℕ) :
    ∀ᶠ j in (hyperfilter ℕ).toFilter, n < j :=
  (eventually_ge_atTop (n + 1)).filter_mono Nat.hyperfilter_le_atTop

/-- Infinite Ramsey for a finite coloring of increasing tuples. -/
theorem infiniteRamsey_increasing {C : Type*} [Finite C] (k : ℕ)
    (color : (Fin k → ℕ) → C) :
    ∃ (g : ℕ → ℕ) (c : C), StrictMono g ∧
      ∀ p : Fin k → ℕ, StrictMono p → color (g ∘ p) = c := by
  classical
  induction k with
  | zero =>
    refine ⟨id, color Fin.elim0, strictMono_id, fun p _ => congrArg color ?_⟩
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    choose d hd using fun p : Fin k → ℕ =>
      finite_range_eventually_eq (fun j => color (Fin.snoc p j))
    have chooseNext (n : ℕ) (a : Fin n → ℕ) :
        ∃ j, (∀ i, a i < j) ∧
          ∀ p : Fin k → Fin n, color (Fin.snoc (a ∘ p) j) = d (a ∘ p) :=
      (((eventually_all.mpr fun i => eventually_larger (a i)).and
        (eventually_all.mpr fun p => hd (a ∘ p)))).exists
    let next (n : ℕ) (a : Fin n → ℕ) : ℕ := (chooseNext n a).choose
    let g (n : ℕ) : ℕ := Nat.strongRecOn n fun n rec => next n (fun i => rec i.val i.isLt)
    have hg (n : ℕ) : g n = next n (fun i => g i.val) := by
      exact Nat.strongRecOn_eq _ _
    have mono : StrictMono g := by
      intro i j hij
      rw [hg j]
      exact (chooseNext j (fun i => g i.val)).choose_spec.1 ⟨i, hij⟩
    obtain ⟨h, c, hm, hc⟩ := ih (fun p => d (g ∘ p))
    refine ⟨g ∘ h, c, mono.comp hm, ?_⟩
    intro p hp
    let n := h (p (Fin.last k))
    let q (i : Fin k) : Fin n :=
      ⟨h (p i.castSucc), hm (hp (Fin.castSucc_lt_last i))⟩
    have hd' := (chooseNext n (fun i => g i.val)).choose_spec.2 q
    have hsnoc : Fin.snoc ((fun i : Fin n => g i.val) ∘ q) (g n) = (g ∘ h) ∘ p := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [n]
      · simp [q]
    rw [hg n] at hsnoc
    rw [← hsnoc, hd']
    exact hc (p ∘ Fin.castSucc) (hp.comp Fin.strictMono_castSucc)

/-- Finite Ramsey for increasing tuples, with a bound depending only on the
arity, the desired size, and the finite color set. -/
theorem finiteRamsey_increasing {C : Type*} [Finite C] (k n : ℕ) :
    ∃ m : ℕ, ∀ color : (Fin k → Fin m) → C,
      ∃ (g : Fin n → Fin m) (c : C), StrictMono g ∧
        ∀ p : Fin k → Fin n, StrictMono p → color (g ∘ p) = c := by
  classical
  by_contra! h
  choose bad hbad using h
  have hn : Nonempty C := ⟨bad 1 (fun _ => 0)⟩
  let extended (p : Fin k → ℕ) (m : ℕ) :=
    if hp : ∀ i, p i < m then bad m (fun i => ⟨p i, hp i⟩) else Classical.arbitrary C
  choose d hd using fun p => finite_range_eventually_eq (extended p)
  obtain ⟨g, c, hg, hc⟩ := infiniteRamsey_increasing k d
  have hsmall : ∀ᶠ m in (hyperfilter ℕ).toFilter, ∀ i : Fin n, g i.val < m :=
    eventually_all.mpr fun i => eventually_larger (g i.val)
  have hmatch : ∀ᶠ m in (hyperfilter ℕ).toFilter,
      ∀ p : Fin k → Fin n, extended (fun j => g (p j).val) m = d (fun j => g (p j).val) :=
    eventually_all.mpr fun p => hd (fun j => g (p j).val)
  obtain ⟨m, hbounds, hcolors⟩ := (hsmall.and hmatch).exists
  let g' (i : Fin n) : Fin m := ⟨g i.val, hbounds i⟩
  have hg' : StrictMono g' := fun _ _ hij => hg hij
  obtain ⟨p, hp, hbadp⟩ := hbad m g' c hg'
  have hdcolor : d (fun j => g (p j).val) = c :=
    hc (fun j => (p j).val) (fun _ _ hij => hp hij)
  apply hbadp
  change bad m (fun i => ⟨g (p i).val, hbounds (p i)⟩) = c
  simpa only [extended, dite_eq_left (fun i => hbounds (p i))] using
    (hcolors p).trans hdcolor


/-- Finite product Ramsey with a separate arity and desired length on each
axis. The monochromaticity concerns every choice of one increasing subtuple
from each of the selected lists. -/
theorem finiteProductRamsey_increasing {C : Type*} [Nonempty C] [Finite C]
    (r : ℕ) (arity len : Fin r → ℕ) :
    ∃ sizes : Fin r → ℕ, ∀ color : (∀ i, Fin (arity i) → Fin (sizes i)) → C,
      ∃ (g : ∀ i, Fin (len i) → Fin (sizes i)) (c : C), (∀ i, StrictMono (g i)) ∧
        ∀ p : ∀ i, Fin (arity i) → Fin (len i), (∀ i, StrictMono (p i)) →
          color (fun i => g i ∘ p i) = c := by
  classical
  induction r generalizing C with
  | zero =>
    refine ⟨Fin.elim0, fun c => ⟨fun i => Fin.elim0 i, c (fun i => Fin.elim0 i),
      fun i => Fin.elim0 i, ?_⟩⟩
    intro p _
    congr
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    obtain ⟨lastSize, hlast⟩ := finiteRamsey_increasing (C := C) (arity 0) (len 0)
    let TailColors := (Fin (arity 0) → Fin lastSize) → C
    let : Nonempty TailColors := ⟨fun _ => Classical.arbitrary C⟩
    let : Finite TailColors := by dsimp [TailColors]; infer_instance
    obtain ⟨sizes, hsizes⟩ := ih (C := TailColors) (arity ∘ Fin.succ) (len ∘ Fin.succ)
    let sizesFull : Fin (r + 1) → ℕ := Fin.cons lastSize sizes
    let join (x : Fin (arity 0) → Fin lastSize)
        (y : ∀ i : Fin r, Fin (arity i.succ) → Fin (sizes i)) :
        ∀ i, Fin (arity i) → Fin (sizesFull i) := Fin.cases x y
    refine ⟨sizesFull, fun color => ?_⟩
    obtain ⟨g, cTail, hg, hc⟩ := hsizes (fun y x => color (join x y))
    obtain ⟨g₀, c, hg₀, hc₀⟩ := hlast cTail
    let gFull : ∀ i, Fin (len i) → Fin (sizesFull i) := Fin.cases g₀ g
    refine ⟨gFull, c, fun i => Fin.cases hg₀ hg i, fun p hp => ?_⟩
    have hjoin :
        (fun i => gFull i ∘ p i) =
          join (g₀ ∘ p 0) (fun i => g i ∘ p i.succ) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hjoin]
    exact (congrFun (hc (fun i => p i.succ) (fun i => hp i.succ)) (g₀ ∘ p 0)).trans
      (hc₀ (p 0) (hp 0))

end
end VC
