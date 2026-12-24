import IGBlueprint.Lib.N11_4SqcRun
import IGBlueprint.Lib.N11_4SqdTop
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N4_1ChainDrive
import IGBlueprint.Lib.N11_3FinStp
import IGBlueprint.Lib.StrongMarkovLive

/-! # Node 11.4, `WholeStep`: a path after a given beginning

`nice_ofFun`: `N11_4Sqc.Nice` for a path which is given by a function. `nice_good`: the simple path of a good stage is nice. `nice_join`: **a nice path, carried
by the chart after a nice path `b` and put after `b`, gives a nice path.** -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shf
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N11_4Sqc
open IGBlueprint.Lib.N17_3Fin (Clocked)
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open QuantumZipper (H Hbar fwdHull)

local notation "I" => unitInterval

theorem i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
theorem i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩

/-- The past of a function with values in the plane. -/
def pst (F : ℝ → Sph) (s : ℝ) : Set ℂ := (fun u => value (F u)) '' Icc 0 s

theorem pt_value {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pst_pt {F : ℝ → Sph} (hp : ∀ u ∈ I, F u ≠ pole) {s : ℝ} (hs : s ≤ 1) : pt '' pst F s = F '' Icc 0 s := by
  unfold pst
  rw [image_image]
  exact image_congr fun u hu => pt_value (hp u ⟨hu.1, hu.2.trans hs⟩)

theorem pst_compact {F : ℝ → Sph} (hF : ContinuousOn F I) (hp : ∀ u ∈ I, F u ≠ pole) {s : ℝ} (hs : s ≤ 1) : IsCompact (pst F s) :=
  isCompact_Icc.image_of_continuousOn fun u hu => by
    have huI : u ∈ I := ⟨hu.1, hu.2.trans hs⟩
    exact ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hp u huI)) ((hF u huI).mono (Icc_subset_Icc_right hs))

/-- **A nice path given by a function.** -/
theorem nice_ofFun {F : ℝ → Sph} (hF : ContinuousOn F I) (hi : InjOn F I) (h0 : F 0 = pt 0) (hp : ∀ u ∈ I, F u ≠ pole)
    (hm : ∀ u ∈ I, F u ∈ closure half) (ho : ∀ s ∈ I, ∀ u ∈ Icc s 1, F u ∈ closure (free (pst F s)))
    (ht : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 → ∃ u ∈ Icc s t, F u ∈ half) : Nice (Curve.ofFun F) := by
  obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun hF
  have hv : ∀ s ∈ I, pt (pth (Curve.ofFun F) (φ s)) = F s := fun s hs => by
    unfold pth; rw [hφ.run s hs]; exact pt_value (hp s hs)
  have hpast : ∀ s ∈ I, past (Curve.ofFun F) (φ s) = pst F s := fun s hs => by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hφ.surj ⟨hu.1, hu.2.trans (hφ.maps hs).2⟩
      rcases le_total r s with h | h
      · exact ⟨r, ⟨hr.1, h⟩, by unfold pth; rw [hφ.run r hr]⟩
      · have e : φ r = φ s := le_antisymm hu.2 (hφ.mono hs hr h)
        exact ⟨s, ⟨hs.1, le_rfl⟩, by unfold pth; rw [e, hφ.run s hs]⟩
    · rintro ⟨r, hr, rfl⟩
      have hrI : r ∈ I := ⟨hr.1, hr.2.trans hs.2⟩
      exact ⟨φ r, ⟨(hφ.maps hrI).1, hφ.mono hrI hs hr.2⟩, by unfold pth; rw [hφ.run r hrI]⟩
  refine ⟨N11_3Fin.simple_ofFun hF hi, hφ.ends.1.trans h0, ?_, ?_, ?_, ?_⟩
  · rw [N5_2.trace_ofFun hF]
    rintro ⟨u, hu, e⟩
    exact hp u hu e
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := hφ.surj hu
    have h1 := hm r hr
    rw [← hv r hr] at h1
    have h2 := shut_pt.1 (show pt _ ∈ closure (pt '' H) from h1)
    rwa [show closure H = Hbar from Complex.closure_setOfPred_lt_im 0] at h2
  · intro s hs u hu
    obtain ⟨r, hr, rfl⟩ := hφ.surj hs
    obtain ⟨x, hx, rfl, hrx⟩ : ∃ x ∈ I, φ x = u ∧ r ≤ x := by
      obtain ⟨x, hx, e⟩ := hφ.surj ⟨hs.1.trans hu.1, hu.2⟩
      rcases le_total r x with h | h
      · exact ⟨x, hx, e, h⟩
      · exact ⟨r, hr, le_antisymm hu.1 (e ▸ hφ.mono hx hr h), le_rfl⟩
    rw [hpast r hr]
    refine shut_pt.1 ?_
    rw [hv x hx]
    exact ho r hr x ⟨hrx, hx.2⟩
  · intro s t hs hst ht1
    obtain ⟨r, hr, rfl⟩ := hφ.surj ⟨hs, hst.le.trans ht1⟩
    obtain ⟨x, hx, rfl⟩ := hφ.surj ⟨hs.trans hst.le, ht1⟩
    have hrx : r < x := lt_of_not_ge fun h => not_lt.2 (hφ.mono hx hr h) hst
    obtain ⟨u, hu, hH⟩ := ht r x hr.1 hrx hx.2
    have huI : u ∈ I := ⟨hr.1.trans hu.1, hu.2.trans hx.2⟩
    refine ⟨φ u, ⟨hφ.mono hr huI hu.1, hφ.mono huI hx hu.2⟩, ?_⟩
    rw [← hv u huI] at hH
    obtain ⟨z, hz, e⟩ := hH
    rw [← OnePoint.coe_injective e]; exact hz

/-- **The simple path of a good stage is nice.** -/
theorem nice_good {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (h0 : 0 < t) (hs : (a.segment t).Simple) : Nice (a.segment t) := by
  have hη : Continuous a.η := N2_5.continuous_eta_of_generated ha.1
  obtain ⟨g1, hl, hW, hz⟩ := ha
  have h1 := isLoewnerTrace_of_isGeneratingTrace (hl ▸ g1.1)
  have hle : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life := fun u => by rw [hl]; exact le_top
  have t0 : (0 : ℝ) < t := h0
  set F : ℝ → Sph := fun r => pt (raw a t r) with hFd
  have hFc : Continuous F := OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  have hpstE : ∀ r ∈ I, pst F r = a.η '' Icc 0 ((t : ℝ) * r).toNNReal := fun r hr => by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨zero_le, Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hs.2 t0.le)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hx2 : (x : ℝ) ≤ t * r := by
        have := NNReal.coe_le_coe.2 hx.2
        rwa [Real.coe_toNNReal _ (mul_nonneg t0.le hr.1)] at this
      refine ⟨x / t, ⟨by positivity, (div_le_iff₀' t0).2 hx2⟩, ?_⟩
      show a.η ((t : ℝ) * (x / t)).toNNReal = _
      rw [mul_div_cancel₀ _ t0.ne', Real.toNNReal_coe]
  have hup : ∀ r s : ℝ, 0 ≤ r → r < s → s ≤ 1 → ∃ v ∈ Icc r s, F v ∈ half := fun r s hr hrs _ => by
    have hx : ((t : ℝ) * r).toNNReal < ((t : ℝ) * s).toNNReal :=
      (Real.toNNReal_lt_toNNReal_iff (mul_pos t0 (hr.trans_lt hrs))).2 (mul_lt_mul_of_pos_left hrs t0)
    obtain ⟨z, hz, hzH⟩ := Supp9D.exists_mem_H_of_isGeneratingTrace (IsLoewnerTrace.isGeneratingTrace (w := a.W) h1)
      hW.1.continuousOn hz hx ENNReal.coe_lt_top
    have e1 : ((((t : ℝ) * r).toNNReal : ℝ≥0) : ℝ) = t * r := Real.coe_toNNReal _ (mul_nonneg t0.le hr)
    have e2 : ((((t : ℝ) * s).toNNReal : ℝ≥0) : ℝ) = t * s := Real.coe_toNNReal _ (mul_nonneg t0.le (hr.trans hrs.le))
    have z1 : (t : ℝ) * r < z := by rw [← e1]; exact_mod_cast hz.1
    have z2 : (z : ℝ) < t * s := by rw [← e2]; exact_mod_cast hz.2
    refine ⟨z / t, ⟨((lt_div_iff₀' t0).2 z1).le, ((div_lt_iff₀' t0).2 z2).le⟩, a.η z, ?_, ?_⟩
    · have h3 : a.η (z : ℝ).toNNReal ∈ H := hzH
      rwa [Real.toNNReal_coe] at h3
    · show _ = pt (a.η ((t : ℝ) * (z / t)).toNNReal)
      rw [mul_div_cancel₀ _ t0.ne', Real.toNNReal_coe]
  have hinj : InjOn F I := by
    obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun (q := F) hFc.continuousOn
    have key : ∀ x ∈ I, ∀ y ∈ I, x < y → F x ≠ F y := fun x hx y hy hxy e => by
      have e1 : φ x = φ y := hs (hφ.maps hx) (hφ.maps hy) (by
        show (Curve.ofFun F).run _ = (Curve.ofFun F).run _
        rw [hφ.run x hx, hφ.run y hy, e])
      have hcon : ∀ r ∈ Icc x y, F r = F x := fun r hr => by
        have hrI : r ∈ I := ⟨hx.1.trans hr.1, hr.2.trans hy.2⟩
        rw [← hφ.run r hrI, ← hφ.run x hx, le_antisymm ((hφ.mono hrI hy hr.2).trans e1.ge) (hφ.mono hx hrI hr.1)]
      have hx0 := mul_nonneg t0.le hx.1
      have hy0 := mul_nonneg t0.le hy.1
      have hxt : (t : ℝ) * x < t * y := mul_lt_mul_of_pos_left hxy t0
      have hE : (fun s : ℝ => a.η s.toNNReal) '' Icc 0 ((t : ℝ) * y) = (fun s : ℝ => a.η s.toNNReal) '' Icc 0 ((t : ℝ) * x) := by
        refine Subset.antisymm ?_ (image_mono (Icc_subset_Icc_right hxt.le))
        rintro _ ⟨r, hr, rfl⟩
        rcases le_total r (t * x) with h | h
        · exact ⟨r, ⟨hr.1, h⟩, rfl⟩
        · refine ⟨t * x, ⟨hx0, le_rfl⟩, ?_⟩
          have h3 := OnePoint.coe_injective (hcon (r / t) ⟨(le_div_iff₀' t0).2 h, (div_le_iff₀' t0).2 hr.2⟩)
          unfold raw at h3
          rw [mul_div_cancel₀ _ t0.ne'] at h3
          exact h3.symm
      have hWc : Continuous fun s : ℝ => a.W s.toNNReal := hW.1.comp continuous_real_toNNReal
      have hW0 : (fun s : ℝ => a.W s.toNNReal) 0 = 0 := by show a.W (Real.toNNReal 0) = 0; rw [Real.toNNReal_zero]; exact hz
      have k1 := N4_1Chain.hcapSet_fwdHull hWc hW0 hx0
      have k2 := N4_1Chain.hcapSet_fwdHull hWc hW0 hy0
      rw [h1.2.2 _ hy0, hE, ← h1.2.2 _ hx0, k1] at k2
      linarith
    intro x hx y hy e
    rcases lt_trichotomy x y with h | h | h
    · exact absurd e (key x hx y hy h)
    · exact h
    · exact absurd e.symm (key y hy x hx h)
  refine nice_ofFun hFc.continuousOn hinj ?_ (fun u _ => OnePoint.coe_ne_infty _) (fun u _ => N4_5.pt_mem_closure_half (g1.2.1 _ (hle _))) ?_ hup
  · show pt (a.η _) = pt 0
    rw [mul_zero, Real.toNNReal_zero, g1.1.1]
  · intro s hs u hu
    have k := Sec6.trace_mem_closure_domain h1 (hW.1.comp continuous_real_toNNReal)
      (by show a.W (Real.toNNReal 0) = 0; rw [Real.toNNReal_zero]; exact hz) (NNReal.coe_nonneg ((t : ℝ) * u).toNNReal)
    simp only [Real.toNNReal_coe] at k
    have e : fwdHull (fun s : ℝ => a.W s.toNNReal) (((t : ℝ) * u).toNNReal : ℝ≥0) = fillH (a.η '' Icc 0 ((t : ℝ) * u).toNNReal) := by
      refine (h1.2.2 _ (NNReal.coe_nonneg _)).trans (congrArg fillH ?_)
      ext z
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hr.2⟩, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r, ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hr.2⟩, by simp only [Real.toNNReal_coe]⟩
    rw [e] at k
    refine shut_pt.2 (closure_mono (Supp9D.H_diff_fillH_anti ?_) k)
    show pst F s ⊆ _
    rw [hpstE s hs]
    exact image_mono (Icc_subset_Icc_right (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hu.1 t0.le)))

/-! ### The join -/

variable {b Y : Curve} {g : SphereMap} {U : Region}

/-- The chart after a path sends a connected neighborhood of the pole to what is not cut off. -/
theorem free_push (hc : ContinuousOn g (closure half)) (hm : MapsTo g half half) (hgp : g pole = pole) {K : Set ℂ} (hK : IsCompact K) {E : Set Sph}
    (hE : IsPreconnected E) (hEh : E ⊆ half) (hEp : E ∈ 𝓝[half] pole) (hd : Disjoint (g '' E) (pt '' K)) : g '' E ⊆ free K := by
  have h1 : Tendsto g (𝓝[half] pole) (𝓝[half] pole) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => hm hz⟩
    have h : Tendsto g (𝓝[half] pole) (𝓝 (g pole)) := (hc pole pole_shut).mono_left (nhdsWithin_mono pole subset_closure)
    rwa [hgp] at h
  obtain ⟨p, hp, hp'⟩ := Filter.nonempty_of_mem (inter_mem (show g ⁻¹' free K ∈ 𝓝[half] pole from h1 (free_nhds hK)) hEp)
  refine free_move hK (hE.image g (hc.mono (hEh.trans subset_closure))) ?_ hd (mem_image_of_mem g hp') hp
  rintro _ ⟨z, hz, rfl⟩
  exact hm (hEh hz)

theorem half_conn : IsPreconnected half := conn_pt.2 (convex_halfSpace_im_gt 0).isPreconnected

theorem run_half (h : Nice Y) : ∀ u ∈ I, Y.run u ∈ closure half := fun u hu => by
  have h1 := h.maps hu
  rw [← pt_pth h.fin hu]
  exact shut_pt.2 (show pth Y u ∈ closure H by rw [show closure H = Hbar from Complex.closure_setOfPred_lt_im 0]; exact h1)

theorem run_out (h : Nice Y) {s u : ℝ} (hs : s ∈ I) (hu : u ∈ Icc s 1) : Y.run u ∈ closure (free (past Y s)) := by
  rw [← pt_pth h.fin ⟨hs.1.trans hu.1, hu.2⟩]
  exact shut_pt.2 (h.out s hs u hu)

theorem past_pt (h : Nice Y) {s : ℝ} (hs : s ≤ 1) : pt '' past Y s = Y.run '' Icc 0 s :=
  pst_pt (F := Y.run) (fun u hu e => h.fin ⟨u, hu, e⟩) hs

/-- **The join of nice paths is nice.** -/
theorem nice_join (hb : Nice b) (hY : Nice Y) (hU : IsComp (half \ b.trace) U) (hg : ChordChart g U b.finish pole)
    (hi : InjOn (fun u => g (Y.run u)) I) (hd : ∀ u ∈ I, g (Y.run u) ∈ b.trace → u = 0)
    (hgn : ∀ u ∈ I, g (Y.run u) ≠ pole) : Nice (b.join (Y.map g)) := by
  obtain ⟨hE, hg0, hgp⟩ := hg
  have hUs : U ⊆ half \ b.trace := by
    obtain ⟨z, -, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  have hc : ContinuousOn g (closure half) := hE.2
  have hgU : g '' half = U := hE.1.2.2.1.image_eq
  have hm : MapsTo g half half := fun z hz => (hUs (hgU ▸ mem_image_of_mem g hz)).1
  have hmc : MapsTo g (closure half) (closure half) := hm.closure_of_continuousOn hc
  have hYm := run_half hY
  have hbm := run_half hb
  have cY : ContinuousOn (fun u => g (Y.run u)) I := hc.comp (N17_2Window.continuous_run Y).continuousOn hYm
  obtain ⟨ψ, hψ⟩ := N17_3Fin.clocked_fun cY
  have hψ' : ∀ s ∈ I, (Y.map g).run (ψ s) = g (Y.run s) := hψ.run
  have s1 : (Y.map g).Simple := N11_3Fin.simple_ofFun cY hi
  have hjn : b.finish = (Y.map g).start := by
    rw [show (Y.map g).start = g (Y.run 0) from hψ.ends.1, show Y.run 0 = pt 0 from hY.start, hg0]
  have hYr : ∀ v ∈ I, (Y.map g).run v ∈ closure half := fun v hv => by
    obtain ⟨s, hs, rfl⟩ := hψ.surj hv
    rw [hψ' s hs]; exact hmc (hYm s hs)
  have hYn : ∀ v ∈ I, (Y.map g).run v ≠ pole := fun v hv => by
    obtain ⟨s, hs, rfl⟩ := hψ.surj hv
    rw [hψ' s hs]; exact hgn s hs
  have hbn : ∀ v ∈ I, b.run v ≠ pole := fun v hv e => hb.fin ⟨v, hv, e⟩
  rw [N1_1J.join_eq]
  have hFc : ContinuousOn (N1_1J.joinF b (Y.map g)) I := (N1_1J.continuous_joinF hjn).continuousOn
  have F1 : ∀ u : ℝ, u ≤ 1 / 2 → N1_1J.joinF b (Y.map g) u = b.run (2 * u) := fun u hu => ite_eq_left hu
  have F2 : ∀ u : ℝ, 1 / 2 < u → N1_1J.joinF b (Y.map g) u = (Y.map g).run (2 * u - 1) := fun u hu => ite_eq_right (not_le.2 hu)
  generalize N1_1J.joinF b (Y.map g) = F at hFc F1 F2 ⊢
  have m1 : ∀ u ∈ I, u ≤ 1 / 2 → 2 * u ∈ I := fun u hu h => ⟨by linarith [hu.1], by linarith⟩
  have m2 : ∀ u ∈ I, 1 / 2 < u → 2 * u - 1 ∈ I := fun u hu h => ⟨by linarith, by linarith [hu.2]⟩
  have hFn : ∀ u ∈ I, F u ≠ pole := fun u hu => by
    rcases le_or_gt u (1 / 2) with h | h
    · rw [F1 u h]; exact hbn _ (m1 u hu h)
    · rw [F2 u h]; exact hYn _ (m2 u hu h)
  have K1 : IsCompact (past b 1) := past_compact hb.fin le_rfl
  have K1t : pt '' past b 1 = b.trace := past_pt hb le_rfl
  have U1 : g '' half ⊆ free (past b 1) := by
    refine free_push hc hm hgp K1 half_conn Subset.rfl self_mem_nhdsWithin ?_
    rw [K1t, hgU]; exact disjoint_left.2 fun p hp => (hUs hp).2
  have mix : ∀ u ∈ I, ∀ v ∈ I, b.run u = (Y.map g).run v → v = 0 := fun u hu v hv e => by
    obtain ⟨s, hs, rfl⟩ := hψ.surj hv
    rw [hψ' s hs] at e
    have h0 := hd s hs (e ▸ ⟨u, hu, rfl⟩)
    subst h0
    exact s1 hv i0 (by rw [hψ' 0 i0]; exact hψ.ends.1.symm)
  refine nice_ofFun hFc ?_ ?_ hFn ?_ ?_ ?_
  · intro u hu v hv e
    rcases le_or_gt u (1 / 2) with h | h <;> rcases le_or_gt v (1 / 2) with h' | h'
    · rw [F1 u h, F1 v h'] at e
      linarith [hb.simple (m1 u hu h) (m1 v hv h') e]
    · rw [F1 u h, F2 v h'] at e
      linarith [mix _ (m1 u hu h) _ (m2 v hv h') e]
    · rw [F2 u h, F1 v h'] at e
      linarith [mix _ (m1 v hv h') _ (m2 u hu h) e.symm]
    · rw [F2 u h, F2 v h'] at e
      linarith [s1 (m2 u hu h) (m2 v hv h') e]
  · rw [F1 0 (by norm_num), mul_zero]; exact hb.start
  · intro u hu
    rcases le_or_gt u (1 / 2) with h | h
    · rw [F1 u h]; exact hbm _ (m1 u hu h)
    · rw [F2 u h]; exact hYr _ (m2 u hu h)
  · intro s hs u hu
    have huI : u ∈ I := ⟨hs.1.trans hu.1, hu.2⟩
    rcases le_or_gt s (1 / 2) with h | h
    · -- the past lies on `b`
      have e : pst F s = past b (2 * s) := by
        ext z
        constructor
        · rintro ⟨r, hr, rfl⟩
          exact ⟨2 * r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by show value (b.run (2 * r)) = value (F r); rw [F1 r (hr.2.trans h)]⟩
        · rintro ⟨r, hr, rfl⟩
          exact ⟨r / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by show value (F (r / 2)) = value (b.run r); rw [F1 _ (by linarith [hr.2]), mul_div_cancel₀ _ two_ne_zero]⟩
      rw [e]
      rcases le_or_gt u (1 / 2) with h' | h'
      · rw [F1 u h']; exact run_out hb (m1 s hs h) ⟨by linarith [hu.1], (m1 u huI h').2⟩
      · rw [F2 u h']
        obtain ⟨r, hr, e'⟩ := hψ.surj (m2 u huI h')
        rw [← e', hψ' r hr]
        have h1 : g (Y.run r) ∈ closure (g '' half) := ((hc _ (hYm r hr)).mono subset_closure).mem_closure_image (hYm r hr)
        refine closure_mono (U1.trans (image_mono (Supp9D.H_diff_fillH_anti (image_mono (Icc_subset_Icc_right (m1 s hs h).2))))) h1
    · -- the past contains `b`
      have hu' : 1 / 2 < u := h.trans_le hu.1
      rw [F2 u hu']
      obtain ⟨r, hr, e1⟩ := hψ.surj (m2 s hs h)
      obtain ⟨x, hx, e2, hrx⟩ : ∃ x ∈ I, ψ x = 2 * u - 1 ∧ r ≤ x := by
        obtain ⟨x, hx, e⟩ := hψ.surj (m2 u huI hu')
        rcases le_total r x with h1 | h1
        · exact ⟨x, hx, e, h1⟩
        · refine ⟨r, hr, le_antisymm (by rw [e1]; linarith [hu.1]) (e ▸ hψ.mono hx hr h1), le_rfl⟩
      rw [← e2, hψ' x hx]
      have h1 := run_out hY hr ⟨hrx, hx.2⟩
      have hK : IsCompact (past Y r) := past_compact hY.fin hr.2
      have h2 : g '' free (past Y r) ⊆ free (pst F s) := by
        refine free_push hc hm hgp (pst_compact hFc hFn hs.2) (free_conn hK) free_half (free_nhds hK) ?_
        rw [pst_pt hFn hs.2, disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
        have hpU : g p ∈ U := hgU ▸ mem_image_of_mem g (free_half hp)
        rcases le_or_gt q (1 / 2) with h3 | h3
        · rw [F1 q h3] at e
          exact (hUs hpU).2 (e ▸ ⟨2 * q, m1 q ⟨hq.1, hq.2.trans hs.2⟩ h3, rfl⟩)
        · rw [F2 q h3] at e
          have hqI : q ∈ I := ⟨hq.1, hq.2.trans hs.2⟩
          obtain ⟨y, hy, hyr, e3⟩ : ∃ y ∈ I, y ≤ r ∧ ψ y = 2 * q - 1 := by
            obtain ⟨y, hy, e⟩ := hψ.surj (m2 q hqI h3)
            rcases le_total y r with h1 | h1
            · exact ⟨y, hy, h1, e⟩
            · exact ⟨r, hr, le_rfl, le_antisymm (e ▸ hψ.mono hr hy h1) (by rw [e1]; linarith [hq.2])⟩
          rw [← e3, hψ' y hy] at e
          have hyh : Y.run y ∈ half := by
            by_contra hn
            exact N11_4Sqd.bdry_out hE (hUs.trans sdiff_subset) (hYm y hy) hn (e ▸ hpU)
          have h4 : Y.run y = p := hE.1.2.2.1.injOn hyh (free_half hp) e
          refine disjoint_left.1 (free_off hK) hp ?_
          rw [past_pt hY hr.2]
          exact ⟨y, ⟨hy.1, hyr⟩, h4⟩
      exact closure_mono h2 ((hc _ (hYm x hx)).mono (free_half.trans subset_closure) |>.mem_closure_image h1)
  · intro s t hs hst ht
    rcases lt_or_ge s (1 / 2) with h | h
    · obtain ⟨u, hu, hH⟩ := hb.thin (2 * s) (2 * min t (1 / 2)) (by linarith) (by have := lt_min hst h; linarith) (by linarith [min_le_right t (1 / 2)])
      refine ⟨u / 2, ⟨by linarith [hu.1], ?_⟩, ?_⟩
      · linarith [hu.2, min_le_left t (1 / 2)]
      · have h1 : u ≤ 1 := by linarith [hu.2, min_le_right t (1 / 2)]
        rw [F1 _ (by linarith), mul_div_cancel₀ _ two_ne_zero, ← pt_pth hb.fin ⟨by linarith [hu.1], h1⟩]
        exact ⟨_, hH, rfl⟩
    · set s' := (s + t) / 2 with hs'
      have hs'I : s' ∈ I := ⟨by rw [hs']; linarith, by rw [hs']; linarith⟩
      have htI : t ∈ I := ⟨by linarith, ht⟩
      obtain ⟨r, hr, e1⟩ := hψ.surj (m2 s' hs'I (by rw [hs']; linarith))
      obtain ⟨x, hx, e2⟩ := hψ.surj (m2 t htI (by linarith))
      have hrx : r < x := lt_of_not_ge fun h1 => by
        have h2 := hψ.mono hx hr h1
        rw [e1, e2] at h2
        rw [hs'] at h2; linarith
      obtain ⟨u, hu, hH⟩ := hY.thin r x hr.1 hrx hx.2
      have huI : u ∈ I := ⟨hr.1.trans hu.1, hu.2.trans hx.2⟩
      have k1 := hψ.mono hr huI hu.1
      have k2 := hψ.mono huI hx hu.2
      rw [e1] at k1
      rw [e2] at k2
      refine ⟨(ψ u + 1) / 2, ⟨?_, by linarith⟩, ?_⟩
      · rw [hs'] at k1; linarith
      · rw [F2 _ (by rw [hs'] at k1; linarith), mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, hψ' u huI, ← pt_pth hY.fin huI]
        exact hm ⟨_, hH, rfl⟩

end IGBlueprint.Lib.N11_4Shf
