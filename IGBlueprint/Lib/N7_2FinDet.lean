import IGBlueprint.Lib.N7_2FinDT
import IGBlueprint.Lib.N7_2FinMark

/-!
# Node 7.2: the density of one force word against another on the avoidance event

`density`: two words with the same positions, total weights equal on every shore where they differ,
and differing only at separate nonzero marks. On an event of curves that end at the pole and avoid
the shores where the words differ, the chordal law of the second word has the density `ell` against
the chordal law of the first word (which is legal).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib.StageLaw
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint

variable {k : ℝ} {u u' : Word}

/-- The changes on one shore: same total, at separate nonzero marks. -/
def Stat {ι : Type} [Fintype ι] (x ρ ρ' : ι → ℝ) : Prop :=
  ∑ i, ρ' i = ∑ i, ρ i ∧ ∀ i, ρ i ≠ ρ' i → x i ≠ 0 ∧ ∀ j, j ≠ i → x i ≠ x j

/-- The exponent of one shore. -/
def ellS {ι : Type} [Fintype ι] (k : ℝ) (s : Side) (x ρ ρ' : ι → ℝ) (c : Curve) : ℝ :=
  blkE k ρ ρ' (fun i => (pk c s).realInv (x i)) fun i => deriv (pk c s).realInv (x i)

/-- **The density.** -/
def ell (k : ℝ) {u u' : Word} (hs : Same u u') (c : Curve) : ℝ :=
  Real.exp (ellS k .left u.xL u.ρL hs.ρL' c + ellS k .right u.xR u.ρR hs.ρR' c -
    lg0 k (wts u) hs.wts' (pos u))

theorem Stat.reg (hu : u.ordered) (hs : Same u u') (hL : Stat u.xL u.ρL hs.ρL')
    (hR : Stat u.xR u.ρR hs.ρR') : (0, pos u) ∈ Reg (wts u) hs.wts' := by
  obtain ⟨-, hl, -, hr⟩ := hu
  intro i hi
  rcases i with i | i
  · obtain ⟨h0, hj⟩ := hL.2 i hi
    refine ⟨fun h => h0 h.symm, fun j hij => ?_⟩
    rcases j with j | j
    · exact hj j fun h => hij (by rw [h])
    · exact ((lt_of_le_of_ne (hl i) h0).trans_le (hr j)).ne
  · obtain ⟨h0, hj⟩ := hR.2 i hi
    refine ⟨fun h => h0 h.symm, fun j hij => ?_⟩
    rcases j with j | j
    · exact ((hl j).trans_lt (lt_of_le_of_ne (hr i) h0.symm)).ne'
    · exact hj j fun h => hij (by rw [h])

theorem Same.transports (hs : Same u u') {a : Drive} (h : a.transports u') : a.transports u := by
  intro t ht
  obtain ⟨h1, h2⟩ := h t ht
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have := h1 (Fin.cast hs.hL.symm i)
    rw [hs.xL] at this
    exact this
  · have := h2 (Fin.cast hs.hR.symm i)
    rw [hs.xR] at this
    exact this

variable {a : Stage}

/-- The marks of the drive as functions of time. -/
def Vs (u : Word) (a : Drive) : Fin u.left.length ⊕ Fin u.right.length → ℝ≥0 → ℝ :=
  Sum.elim (fun i t => a.left u i t) (fun i t => a.right u i t)

theorem stm_eq (u : Word) (a : Drive) (t : ℝ≥0) :
    stm u.left.length u.right.length a t = st a.W (Vs u a) t := by
  refine Prod.ext rfl (funext fun i => ?_)
  rcases i with i | i <;> rfl

theorem det_reg (hs : Same u u') (hL : Stat u.xL u.ρL hs.ρL')
    (hR : Stat u.xR u.ρR hs.ρR') (hc : Continuous a.W ∧ ∀ s i, Continuous (a.V s i))
    (h0 : a.W 0 = 0) (hl : a.life = ⊤)
    (htr : a.toDrive.transports u)
    (shL : u.ρL ≠ hs.ρL' → Shore a .left) (shR : u.ρR ≠ hs.ρR' → Shore a .right) (t : ℝ≥0) :
    stm _ _ a.toDrive t ∈ Reg (wts u) hs.wts' := by
  have hl0 := left_nonpos hc.1 h0 htr hl
  have hr0 := right_nonneg hc.1 h0 htr hl
  rw [stm_eq]
  intro i hi
  rcases i with i | i
  · have hh := shL fun h => hi (congrFun h i)
    obtain ⟨hx0, hxj⟩ := hL.2 i hi
    have hM := fun j => mk_left hh htr j
    have hxi := (hM i).mem.resolve_right hx0
    have hneg : a.toDrive.left u i t - a.W t < 0 := by
      have := hh.fl_pos hxi t
      rw [← (hM i).eq hxi t] at this
      simpa [Side.sign] using this
    refine ⟨fun h => hneg.ne (sub_eq_zero.2 h.symm), fun j hij => ?_⟩
    rcases j with j | j
    · intro h
      refine (hM i).ne hh (hM j) hxi (hxj j fun h => hij (by rw [h])) t ?_
      exact congrArg (· - a.W t) h
    · intro h
      have h1 : a.toDrive.left u i t = a.toDrive.right u j t := h
      have := hr0 j t
      linarith
  · have hh := shR fun h => hi (congrFun h i)
    obtain ⟨hx0, hxj⟩ := hR.2 i hi
    have hM := fun j => mk_right hh htr j
    have hxi := (hM i).mem.resolve_right hx0
    have hpos : 0 < a.toDrive.right u i t - a.W t := by
      have := hh.fl_pos hxi t
      rw [← (hM i).eq hxi t] at this
      simpa [Side.sign] using this
    refine ⟨fun h => hpos.ne' (sub_eq_zero.2 h.symm), fun j hij => ?_⟩
    rcases j with j | j
    · intro h
      have h1 : a.toDrive.right u i t = a.toDrive.left u j t := h
      have := hl0 j t
      linarith
    · intro h
      refine (hM i).ne hh (hM j) hxi (hxj j fun h => hij (by rw [h])) t ?_
      exact congrArg (· - a.W t) h

theorem det_acc (hs : Same u u') (i : Fin u.left.length ⊕ Fin u.right.length)
    (hi : wts u i ≠ hs.wts' i) (a : Drive) (t : ℝ≥0) :
    acc (wts u) hs.wts' a.W (Vs u a) t i =
      ∫ r in (0 : ℝ)..t, 2 / (Vs u a i r.toNNReal - a.W r.toNNReal) ^ 2 := by
  simp only [acc, vel, st, ite_eq_right hi]

theorem ellS_same {ι : Type} [Fintype ι] (k : ℝ) (s : Side) (x ρ : ι → ℝ) (c : Curve) :
    ellS k s x ρ ρ c = 0 := by simp [ellS, blkE]

theorem det_left (hs : Same u u') (hL : Stat u.xL u.ρL hs.ρL') (hc : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) (htr : a.toDrive.transports u)
    (shL : u.ρL ≠ hs.ρL' → Shore a .left) :
    SideLim k atTop (-1) u.ρL hs.ρL' (fun i t => a.toDrive.left u i t - a.W t)
      (fun i t => acc (wts u) hs.wts' a.W (Vs u a.toDrive) t (.inl i))
      (ellS k .left u.xL u.ρL hs.ρL' a.path) := by
  by_cases h : u.ρL = hs.ρL'
  · rw [← h, ellS_same]
    exact SideLim.same _ _ _ _ fun i => Eventually.of_forall fun t => by
      linarith [left_nonpos hc h0 htr hl i t]
  · exact (shL h).sideLim (fun i => mk_left (shL h) htr i) hL.1 hL.2
      fun i hi t => det_acc hs (.inl i) hi a.toDrive t

theorem det_right (hs : Same u u') (hR : Stat u.xR u.ρR hs.ρR') (hc : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) (htr : a.toDrive.transports u)
    (shR : u.ρR ≠ hs.ρR' → Shore a .right) :
    SideLim k atTop 1 u.ρR hs.ρR' (fun i t => a.toDrive.right u i t - a.W t)
      (fun i t => acc (wts u) hs.wts' a.W (Vs u a.toDrive) t (.inr i))
      (ellS k .right u.xR u.ρR hs.ρR' a.path) := by
  by_cases h : u.ρR = hs.ρR'
  · rw [← h, ellS_same]
    exact SideLim.same _ _ _ _ fun i => Eventually.of_forall fun t => by
      linarith [right_nonneg hc h0 htr hl i t]
  · exact (shR h).sideLim (fun i => mk_right (shR h) htr i) hR.1 hR.2
      fun i hi t => det_acc hs (.inr i) hi a.toDrive t

theorem det_pot (hs : Same u u') (hL : Stat u.xL u.ρL hs.ρL')
    (hR : Stat u.xR u.ρR hs.ρR') (hc : Continuous a.W)
    (h0 : a.W 0 = 0) (hl : a.life = ⊤) (htr : a.toDrive.transports u)
    (shL : u.ρL ≠ hs.ρL' → Shore a .left) (shR : u.ρR ≠ hs.ρR' → Shore a .right) :
    Tendsto (fun t => lgM k (wts u) hs.wts' a.W (Vs u a.toDrive) t) atTop
      (𝓝 (ellS k .left u.xL u.ρL hs.ρL' a.path + ellS k .right u.xR u.ρR hs.ρR' a.path)) :=
  pot_lim (det_left hs hL hc h0 hl htr shL) (det_right hs hR hc h0 hl htr shR) (W := a.W)
    (A := acc (wts u) hs.wts' a.W (Vs u a.toDrive)) (S := st a.W (Vs u a.toDrive))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem det_dn (hs : Same u u') (hc : Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) (n : ℕ) :
    dn k hs n (toPS _ _ a.toDrive) = Real.exp
      (lgM k (wts u) hs.wts' a.W (Vs u a.toDrive) (PS.hz n) - lg0 k (wts u) hs.wts' (pos u)) := by
  have hf := toPS_eq (nL := u.left.length) (nR := u.right.length) hc
  have e1 : (toPS u.left.length u.right.length a.toDrive).W = a.W := funext fun t => by
    simp only [PS.W, hf]; rfl
  have e2 : (toPS u.left.length u.right.length a.toDrive).V = Vs u a.toDrive :=
    funext fun i => funext fun t => by simp only [PS.V, hf, stm_eq]; rfl
  simp only [dn, PS.lg, e1, e2]

theorem tendsto_hz : Tendsto PS.hz atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  unfold PS.hz
  exact le_self_add

theorem det_tend (hs : Same u u') (hc : Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) {E : ℝ}
    (h : Tendsto (fun t => lgM k (wts u) hs.wts' a.W (Vs u a.toDrive) t) atTop (𝓝 E)) :
    Tendsto (fun n => dn k hs n (toPS _ _ a.toDrive)) atTop
      (𝓝 (Real.exp (E - lg0 k (wts u) hs.wts' (pos u)))) := by
  have h1 : Tendsto (fun n => lgM k (wts u) hs.wts' a.W (Vs u a.toDrive) (PS.hz n)) atTop (𝓝 E) :=
    h.comp tendsto_hz
  simp only [det_dn hs hc]
  exact (h1.sub_const _).rexp

/-- **The deterministic limit.** -/
theorem det (hs : Same u u') (hL : Stat u.xL u.ρL hs.ρL')
    (hR : Stat u.xR u.ρR hs.ρR') (hc : Continuous a.W ∧ ∀ s i, Continuous (a.V s i))
    (hg : a.generated) (hsim : N2_8.SimpleStage a) (h0 : a.W 0 = 0) (hl : a.life = ⊤)
    (htr : a.toDrive.transports u)
    (haL : u.ρL ≠ hs.ρL' → Disjoint a.path.trace Side.left.physicalRay)
    (haR : u.ρR ≠ hs.ρR' → Disjoint a.path.trace Side.right.physicalRay) :
    (∀ t, stm _ _ a.toDrive t ∈ Reg (wts u) hs.wts') ∧
      Tendsto (fun n => dn k hs n (toPS _ _ a.toDrive)) atTop (𝓝 (ell k hs a.path)) := by
  have shL : u.ρL ≠ hs.ρL' → Shore a .left := fun h => ⟨hc.1, hg, hsim, h0, hl, haL h⟩
  have shR : u.ρR ≠ hs.ρR' → Shore a .right := fun h => ⟨hc.1, hg, hsim, h0, hl, haR h⟩
  exact ⟨det_reg hs hL hR hc h0 hl htr shL shR,
    det_tend hs hc (det_pot hs hL hR hc.1 h0 hl htr shL shR)⟩

/-- **The density of one word against another on an avoidance event.** -/
theorem density (hk : ordinary k) (hu : u.legal) (hu' : u'.ready) (hs : Same u u')
    (hL : Stat u.xL u.ρL hs.ρL') (hR : Stat u.xR u.ρR hs.ρR') {C : Set Curve}
    (hC : MeasurableSet C) (hCp : ∀ c ∈ C, c.finish = pole)
    (haL : u.ρL ≠ hs.ρL' → ∀ c ∈ C, Disjoint c.trace Side.left.physicalRay)
    (haR : u.ρR ≠ hs.ρR' → ∀ c ∈ C, Disjoint c.trace Side.right.physicalRay) :
    AEMeasurable (C.indicator (ell k hs)) (chordal k u) ∧ ∀ A, MeasurableSet A →
      chordal k u' (A ∩ C) = ∫⁻ c in A ∩ C, ENNReal.ofReal (ell k hs c) ∂chordal k u := by
  refine density_law hk hu hu' hs (Stat.reg hu.1 hs hL hR) hC ?_ ?_
  · filter_upwards [ae_facts hk (N5_2.ready_of_legal hu)] with a ⟨hf, hg, hsim, h0, htr, hl⟩ hc
    exact det hs hL hR ⟨hf.1, hf.2.1⟩ hg hsim h0 (hl hu) htr (fun h => haL h _ hc)
      fun h => haR h _ hc
  · filter_upwards [ae_facts hk hu'] with a ⟨hf, hg, hsim, h0, htr, _⟩ hc
    have hl : a.life = ⊤ := N4_5ZE.life_top_of_pole hg (by
      rw [← hCp _ hc]; exact N9_8.run_mem_trace _ 1)
    exact ⟨hl, det hs hL hR ⟨hf.1, hf.2.1⟩ hg hsim h0 hl (hs.transports htr)
      (fun h => haL h _ hc) fun h => haR h _ hc⟩

end IGBlueprint.Lib.N7_2Fin
