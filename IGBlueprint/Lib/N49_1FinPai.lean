import IGBlueprint.Lib.N49_1FinSam
import IGBlueprint.Lib.N23_1AccessAtCut

/-!
# Node 49.1, change of the target: two branches of one curve

`Pair u v A r r'`: `r`, `r'` are the branches of the curve `A` to `u` and `v`. `kap` is the time of the branch to `v` as a function of the
time of the branch to `u`. `Pair.back`: the two changes of time are inverse. `Pair.det`: **an event before a time of the branch to `u` is
read from the branch to `v`.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N47_2Fin (Whole)

structure Pair (u v : ℂ) (A : Curve) (r r' : Radial) : Prop where
  hr : Whole r
  hu : u ∈ H
  hr' : Whole r'
  hv : v ∈ H
  st : A.start = pt 0
  tr : A.trace = closure half
  pu : A.projectsTo half (pt u) (r.path.map (diskToHalf u))
  pv : A.projectsTo half (pt v) (r'.path.map (diskToHalf v))
  F : Fine u r
  F' : Fine v r'

variable {u v ζ : ℂ} {A : Curve} {r r' : Radial} {W : Angle} {T : ℝ≥0} {y y' : ℝ → ℂ}

theorem Pair.symm (L : Pair u v A r r') : Pair v u A r' r := ⟨L.hr', L.hv, L.hr, L.hu, L.st, L.tr, L.pv, L.pu, L.F', L.F⟩

/-- The new time. -/
def kap (W : Angle) (ζ : ℂ) (T : ℝ≥0) : ℝ := rho W T (fun s => radialMap W s.toNNReal ζ) T

theorem kap_eq (h : Old W T ζ y) : kap W ζ T = rho W T y T := by
  have e : ∀ s, pv W T (fun s => radialMap W s.toNNReal ζ) s = pv W T y s := fun s => by
    have hm : cl T s ∈ Icc (0:ℝ) T := cl_mem s
    show radialMap W (cl T s).toNNReal ζ * _ = _
    rw [N21_3.radialMap_eq_of_le h.sol (Real.toNNReal_le_iff_le_coe.2 hm.2), Real.coe_toNNReal _ hm.1]; rfl
  unfold kap rho; simp only [e]

/-- The time in a longer interval. -/
theorem rho_restr (h : Old W T ζ y) {t : ℝ≥0} (ht : t ≤ T) : Old W t ζ y ∧ kap W ζ t = rho W T y t := by
  have h1 : Old W t ζ y := ⟨h.cont, N21_3.diskSol_restrict h.sol ht⟩
  refine ⟨h1, ?_⟩
  rw [kap_eq h1]
  unfold rho
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  have hs' : s ∈ Icc (0:ℝ) T := ⟨hs.1, hs.2.trans (by exact_mod_cast ht)⟩
  show rr (pv W t y s) = rr (pv W T y s)
  unfold pv; rw [cl_eq hs, cl_eq hs']

theorem kap_nonneg (h : Old W T ζ y) : 0 ≤ kap W ζ T := by rw [kap_eq h]; exact h.rho_nonneg T.coe_nonneg

namespace Pair

variable (L : Pair u v A r r')
include L

theorem old (h : cz u v ∈ r.dom T) : ∃ y, Old r.W T (cz u v) y := by
  obtain ⟨y, hy⟩ := h; exact ⟨y, L.hr.cont, hy⟩

theorem alive_iff : pt v ∈ Ur u r T ↔ cz u v ∈ r.dom T := by
  unfold Ur
  rw [image_image, ← toHalf_cz L.hu L.hv]
  exact (isEmb L.hu).injective.mem_set_image

/-- **The change of time and its inverse.** -/
theorem back (h : cz u v ∈ r.dom T) : Ur v r' (kap r.W (cz u v) T).toNNReal = Ur u r T ∧ cz v u ∈ r'.dom (kap r.W (cz u v) T).toNNReal ∧
    (kap r'.W (cz v u) (kap r.W (cz u v) T).toNNReal).toNNReal = T := by
  have key : ∀ {u v : ℂ} {r r' : Radial} (L : Pair u v A r r') {T : ℝ≥0}, cz u v ∈ r.dom T →
      Ur v r' (kap r.W (cz u v) T).toNNReal = Ur u r T := by
    intro u v r r' L T h
    obtain ⟨y, hy⟩ := L.old h
    rw [kap_eq hy]
    exact (drv_link L.hr L.hu L.hr' L.hv L.st L.tr L.pu L.pv L.F.start L.F'.start hy le_rfl).1
  have h1 := key L h
  have h2 : cz v u ∈ r'.dom (kap r.W (cz u v) T).toNNReal := by
    rw [← L.symm.alive_iff, h1]
    exact ⟨pt 0, ⟨0, zero_dom L.hr T, rfl⟩, toHalf_zero⟩
  refine ⟨h1, h2, ?_⟩
  have h3 := (key L.symm h2).trans h1
  exact (dom_maps L.hr.cont L.hr.cont (Ur_inj L.hu h3)).1

/-- The branch to `v` in the new time. -/
theorem link (h : Old r.W T (cz u v) y) {s : ℝ≥0} (hs : s ≤ T) :
    r'.W (rho r.W T y s).toNNReal = mm (bet r.W T y (ang u v) s) (y s) (r.W s) ∧
      r'.V 1 (rho r.W T y s).toNNReal = mm (bet r.W T y (ang u v) s) (y s) (r.V 1 s) :=
  ⟨(drv_link L.hr L.hu L.hr' L.hv L.st L.tr L.pu L.pv L.F.start L.F'.start h hs).2.2,
    mark_link L.hr L.hu L.hr' L.hv L.st L.tr L.pu L.pv L.F L.F' h hs⟩

theorem same (K : ℝ) (g : HField) (h : cz u v ∈ r.dom T) (hs : (⟨u, r, 1, T⟩ : OneCut).separated) :
    Same K g ⟨u, r, 1, T⟩ ⟨v, r', 1, (kap r.W (cz u v) T).toNNReal⟩ := by
  obtain ⟨y, hy⟩ := L.old h
  rw [kap_eq hy]
  exact same_of L.hr L.hu L.hr' L.hv L.st L.tr L.pu L.pv L.F L.F' hy K g hs

end Pair

/-- A surviving point survives for a while. -/
theorem right_open (h : Whole r) {τ : ℝ≥0} {z : ℂ} (hz : z ∈ r.dom τ) : ∃ δ > (0 : ℝ), ∀ s : ℝ≥0, (s : ℝ) < τ+δ → z ∈ r.dom s := by
  have hd : ∀ t, r.dom t = connectedComponentIn (D \ r.tip '' Icc 0 t) 0 := fun t => (h.gen t).2.2.2.2.2
  rw [hd τ] at hz
  let J := r.tip '' Icc 0 τ
  have hO : IsOpen (D \ J) := Metric.isOpen_ball.sdiff (isCompact_Icc.image h.tip_cont).isClosed
  have h0 : (0 : ℂ) ∈ D \ J := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hz
    exact hz
  have hU : IsPathConnected (connectedComponentIn (D \ J) 0) :=
    hO.connectedComponentIn.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 h0)
  obtain ⟨γ, hγ⟩ := hU.joinedIn 0 (mem_connectedComponentIn h0) z hz
  have hK : IsCompact (range γ) := isCompact_range γ.continuous
  have hKs : range γ ⊆ D \ J := by
    rintro _ ⟨t, rfl⟩
    exact connectedComponentIn_subset _ _ (hγ t)
  have hop : IsOpen (r.tip ⁻¹' (range γ)ᶜ) := hK.isClosed.isOpen_compl.preimage h.tip_cont
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hop τ fun h => (hKs h).2 ⟨τ, ⟨bot_le, le_rfl⟩, rfl⟩
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [hd s]
  refine (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩ ?_ ⟨1, γ.target⟩
  intro x hx
  refine ⟨(hKs hx).1, ?_⟩
  rintro ⟨u, hu, rfl⟩
  rcases le_or_gt u τ with h | h
  · exact (hKs hx).2 ⟨u, ⟨bot_le, h⟩, rfl⟩
  · refine hb ?_ hx
    have h1 : (τ : ℝ) < u := NNReal.coe_lt_coe.2 h
    have h2 : (u : ℝ) ≤ s := NNReal.coe_le_coe.2 hu.2
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.2 h1)]
    linarith

/-- **Two pairs with the same branch to `v` up to the time `q` have the same branch to `u` up to the new time.** -/
theorem agree {A₁ A₂ : Curve} {r₁ r₁' r₂ r₂' : Radial} (L₁ : Pair u v A₁ r₁ r₁') (L₂ : Pair u v A₂ r₂ r₂') {q : ℝ≥0}
    (hW : EqOn r₁'.W r₂'.W (Iic q)) (hV : EqOn (r₁'.V 1) (r₂'.V 1) (Iic q)) (h : cz v u ∈ r₁'.dom q) :
    cz v u ∈ r₂'.dom q ∧ kap r₁'.W (cz v u) q = kap r₂'.W (cz v u) q ∧ ∀ x : ℝ≥0, (x:ℝ) ≤ kap r₁'.W (cz v u) q →
      r₁.W x = r₂.W x ∧ r₁.V 1 x = r₂.V 1 x := by
  obtain ⟨y, h1⟩ := L₁.symm.old h
  have h2 : Old r₂'.W q (cz v u) y := ⟨L₂.hr'.cont, by rw [← N23_1.diskSol_eq_of_prefix hW]; exact h1.sol⟩
  have e : ∀ s, pv r₁'.W q y s = pv r₂'.W q y s := fun s => by
    unfold pv; rw [hW (show (cl q s).toNNReal ≤ q from Real.toNNReal_le_iff_le_coe.2 (cl_mem s).2)]
  have e1 : rho r₁'.W q y = rho r₂'.W q y := by funext s; unfold rho; simp only [e]
  have e2 : bet r₁'.W q y (ang v u) = bet r₂'.W q y (ang v u) := by funext s; unfold bet; simp only [e]
  refine ⟨⟨y, h2.sol⟩, by rw [kap_eq h1, kap_eq h2, e1], fun x hx => ?_⟩
  rw [kap_eq h1] at hx
  have h3 := h1.th_mem ⟨x.coe_nonneg, hx⟩
  set s : ℝ≥0 := ⟨_, h3.1⟩
  have hs : s ≤ q := by exact_mod_cast h3.2
  have h4 : (rho r₁'.W q y s).toNNReal = x := by
    show (rho r₁'.W q y (th r₁'.W q y x)).toNNReal = x
    rw [h1.rho_th, Real.toNNReal_coe]
  have l1 := L₁.symm.link h1 hs
  have l2 := L₂.symm.link h2 hs
  rw [h4] at l1
  rw [← e1, ← e2, h4, ← hW hs, ← hV hs] at l2
  exact ⟨l1.1.trans l2.1.symm, l1.2.trans l2.2.symm⟩

/-- **The event is read from the branch to `v`.** -/
theorem det {A₁ A₂ : Curve} {r₁ r₁' r₂ r₂' : Radial} (L₁ : Pair u v A₁ r₁ r₁') (L₂ : Pair u v A₂ r₂ r₂') {T₁ T₂ t s : ℝ≥0} (hts : t < s)
    (hW : EqOn r₁'.W r₂'.W (Iic s)) (hV : EqOn (r₁'.V 1) (r₂'.V 1) (Iic s))
    (hT : ∀ x x' : ℚ≥0, x < x' → (∀ z : ℝ≥0, z ≤ x' → r₁.W z = r₂.W z ∧ r₁.V 1 z = r₂.V 1 z) → T₁ ≤ x → T₂ ≤ x)
    (h : cz u v ∈ r₁.dom T₁ ∧ (kap r₁.W (cz u v) T₁).toNNReal ≤ t) :
    cz u v ∈ r₂.dom T₂ ∧ (kap r₂.W (cz u v) T₂).toNNReal ≤ t := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨-, b2, b3⟩ := L₁.back h1
  set a := (kap r₁.W (cz u v) T₁).toNNReal with ha
  -- a later time at which `u` survives
  obtain ⟨δ, hδ, h3⟩ := right_open L₁.hr' b2
  obtain ⟨a', ha1, ha2⟩ : ∃ a' : ℝ≥0, a < a' ∧ (a' : ℝ) < a + δ ∧ a' ≤ s := by
    obtain ⟨e, he, he'⟩ : ∃ e : ℝ≥0, 0 < e ∧ (e:ℝ) < δ := ⟨(δ/2).toNNReal, Real.toNNReal_pos.2 (by linarith), by
      rw [Real.coe_toNNReal _ (by linarith)]; linarith⟩
    refine ⟨min (a + e) s, lt_min (lt_add_of_pos_right a he) (h2.trans_lt hts), ?_, min_le_right _ _⟩
    refine lt_of_le_of_lt (NNReal.coe_le_coe.2 (min_le_left _ _)) ?_
    rw [NNReal.coe_add]; linarith
  have h4 : cz v u ∈ r₁'.dom a' := h3 a' ha2.1
  obtain ⟨y, h5⟩ := L₁.symm.old h4
  have h6 : Old r₂'.W a' (cz v u) y :=
    ⟨L₂.hr'.cont, by rw [← N23_1.diskSol_eq_of_prefix (hW.mono (Iic_subset_Iic.2 ha2.2))]; exact h5.sol⟩
  have e1 : ∀ q : ℝ≥0, q ≤ a' → kap r₁'.W (cz v u) q = rho r₁'.W a' y q ∧ kap r₂'.W (cz v u) q = rho r₁'.W a' y q := fun q hq => by
    have h7 := (rho_restr h5 hq).2
    have h8 : cz v u ∈ r₁'.dom q := ⟨y, (rho_restr h5 hq).1.sol⟩
    have h9 := agree L₁ L₂ (hW.mono (Iic_subset_Iic.2 (hq.trans ha2.2))) (hV.mono (Iic_subset_Iic.2 (hq.trans ha2.2))) h8
    exact ⟨h7, by rw [← h9.2.1, h7]⟩
  have e2 : (T₁ : ℝ) = rho r₁'.W a' y a := by
    rw [← (e1 a ha1.le).1, ← b3, Real.coe_toNNReal _ (kap_nonneg (rho_restr h5 ha1.le).1)]
  -- the second time is not later
  have h7 : (T₂ : ℝ) ≤ T₁ := by
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have h8 : (T₁:ℝ) < min c (rho r₁'.W a' y a') := lt_min hc (by rw [e2]; exact h5.rho_mono (by exact_mod_cast ha1))
    obtain ⟨x', hx1, hx2⟩ := exists_rat_btwn h8
    obtain ⟨x, hx3, hx4⟩ := exists_rat_btwn hx1
    have p1 : (0:ℚ) ≤ x := by exact_mod_cast (T₁.coe_nonneg.trans hx3.le)
    have p2 : (0:ℚ) ≤ x' := by exact_mod_cast (T₁.coe_nonneg.trans hx1.le)
    have h9 := agree L₁ L₂ (hW.mono (Iic_subset_Iic.2 ha2.2)) (hV.mono (Iic_subset_Iic.2 ha2.2)) h4
    have h10 := hT ⟨x, p1⟩ ⟨x', p2⟩ (by exact_mod_cast hx4) (fun z hz => h9.2.2 z (by
      rw [(e1 a' le_rfl).1]
      have : (z:ℝ) ≤ x' := by exact_mod_cast hz
      exact this.trans (hx2.le.trans (min_le_right _ _)))) (by
        rw [← NNReal.coe_le_coe]; exact hx3.le)
    have h11 : (T₂:ℝ) ≤ x := by exact_mod_cast h10
    exact h11.trans ((hx4.trans (hx2.trans_le (min_le_left _ _))).le)
  have h8 := h5.th_mem (s := a) ⟨T₂.coe_nonneg, h7.trans e2.le⟩
  set b : ℝ≥0 := ⟨_, h8.1⟩
  have hb : b ≤ a := by exact_mod_cast h8.2
  have e3 : (kap r₂'.W (cz v u) b).toNNReal = T₂ := by
    rw [(e1 b (hb.trans ha1.le)).2]
    show (rho r₁'.W a' y (th r₁'.W a' y T₂)).toNNReal = T₂
    rw [h5.rho_th, Real.toNNReal_coe]
  obtain ⟨-, c2, c3⟩ := L₂.symm.back (T := b) ⟨y, (rho_restr h6 (hb.trans ha1.le)).1.sol⟩
  rw [e3] at c2 c3
  exact ⟨c2, by rw [c3]; exact hb.trans h2⟩

end IGBlueprint.Lib.N49_1Fin
