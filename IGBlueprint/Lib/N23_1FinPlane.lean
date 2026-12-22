import IGBlueprint.Lib.N23_1FinEvent
import IGBlueprint.Lib.N23_1FinGen
import IGBlueprint.Lib.N23_1SimpleLift
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.SphereTopology

/-! The logarithmic lift of the whole-plane one-force path never returns.
Each early rational cut reads a compact later time block as interior tips
of the reciprocal radial ray, where the two lifts differ by a
single-valued function. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew

/-- Any measurable driver event which holds for every one-force radial law
holds for the reciprocal radial rays at all rational cuts. -/
theorem ae_inward_mem {q ρ μ : ℝ} (hρ : -2 < ρ) {P : Measure PlaneRay} (hP : PlaneLaw q ρ μ P)
    {S : Set Angle} (hS : MeasurableSet S)
    (hr : ∀ w x, x ∈ Icc (0 : ℝ) (2*π) → ∀ᵐ r ∂OneRadial q ρ (-μ) w x, r.W ∈ S) :
    ∀ᵐ a ∂P, ∀ s : ℚ, (a.inward (s : ℝ)).W ∈ S := by
  obtain ⟨-,hgen,hall⟩ := hP
  refine ae_all_iff.2 fun s => ?_
  obtain ⟨-,-,-,-,-,-,hK⟩ := hall (s : ℝ)
  let B : Set Radial := Radial.W ⁻¹' Sᶜ
  have hBm : MeasurableSet B := N20_1R.measurable_W hS.compl
  have h1 := hK univ B MeasurableSet.univ hBm
  have hnull : P {a | a.inward (s : ℝ) ∈ B} = 0 := by
    have he : {a : PlaneRay | a.inward (s : ℝ) ∈ B} =
        {a | a.record ρ (s : ℝ) ∈ univ ∧ a.inward (s : ℝ) ∈ B} := by ext a; simp
    rw [he]
    refine h1.trans ?_
    rw [preimage_univ,Measure.restrict_univ,lintegral_congr_ae (g := fun _ => 0) ?_,lintegral_zero]
    filter_upwards [hgen] with a ha
    obtain ⟨-,-,-,hs⟩ := ha.1 (s : ℝ)
    have hX := (hs (s : ℝ) le_rfl).1
    have hx : a.v (s : ℝ)+2*π-a.w (s : ℝ) ∈ Icc 0 (2*π) := by
      unfold PlaneRay.v
      unfold fullTurn at hX
      constructor <;> linarith [hX.1,hX.2]
    have hm := N20_1R.measurable_W
    calc radial q (-μ) (CircleWord.reciprocal (a.w s) (a.v s) ρ) B
      _ = ((radial q (-μ) (CircleWord.reciprocal (a.w s) (a.v s) ρ)).map Radial.W) Sᶜ :=
        (Measure.map_apply hm hS.compl).symm
      _ = ((OneRadial q ρ (-μ) (a.w s) (a.v s+2*π-a.w s)).map Radial.W) Sᶜ := by
        rw [N20_1R.REC q ρ (-μ) (a.w s) (a.v s) hρ hx]
      _ = OneRadial q ρ (-μ) (a.w s) (a.v s+2*π-a.w s) (Radial.W ⁻¹' Sᶜ) := Measure.map_apply hm hS.compl
      _ = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [hr (a.w s) _ hx] with r h1 h2
        exact h2 h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with a ha
  by_contra hn
  exact ha hn

/-- The logarithm of a radial tip with injective lift belongs to the event. -/
theorem ae_mem_simpleLiftEvent {q ρ μ w x : ℝ} (hq : flowing q) (hρ : -2 < ρ) (hx : x ∈ Icc 0 (2*π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, r.W ∈ SimpleLiftEvent := by
  filter_upwards [ae_coverTip_injective (μ := μ) (w := w) hq hρ hx] with r hr
  exact mem_simpleLiftEvent (L := fun t => Complex.I*radialCoverTip r.W t) hr.1.cont hr.1.gen0
    (continuous_const.mul (continuous_coverTip hr.1)) (fun t => radialCoverTip_exp hr.1.cont (hr.1.gen0 t))
    (fun s t h => hr.2 (mul_left_cancel₀ Complex.I_ne_zero h))

/-- The reciprocal exterior chart is the coordinate times a single-valued
exponential. -/
theorem exists_recip_log {K : Set ℂ} {s : ℝ} {f : SphereMap} (hf : reciprocalDisk K s f) (hK : (0 : ℂ) ∈ K) :
    ∃ M : ℂ → ℂ, ContinuousOn M D ∧ ∀ z ∈ D, N24_5Ray.recip f z = z*Complex.exp (M z) := by
  have h0 := N24_5Ray.recip_zero hf
  have hd := N24_5Ray.differentiableOn_recip hf hK
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hD : IsOpen D := isOpen_ball
  let m : ℂ → ℂ := dslope (N24_5Ray.recip f) 0
  have hm (z : ℂ) : N24_5Ray.recip f z = z*m z := by
    have h := sub_smul_dslope (N24_5Ray.recip f) 0 z
    rw [h0,sub_zero,sub_zero,smul_eq_mul] at h
    exact h.symm
  have hmc : ContinuousOn m D :=
    (continuousOn_dslope (hD.mem_nhds h0D)).2 ⟨hd.continuousOn,hd.differentiableAt (hD.mem_nhds h0D)⟩
  have hmne : ∀ z ∈ D, m z ≠ 0 := by
    intro z hz hmz
    by_cases hz0 : z = 0
    · subst hz0
      have h1 : m 0 = deriv (N24_5Ray.recip f) 0 := dslope_same _ _
      have h2 : deriv (N24_5Ray.recip f) 0 = (Real.exp (-s) : ℂ) := hf.2.2
      rw [h1,h2] at hmz
      exact (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hmz
    · have h1 := hm z
      rw [hmz,mul_zero] at h1
      exact hz0 (N24_5Ray.injOn_recip hf hK hz h0D (h1.trans h0.symm))
  obtain ⟨M,hMc,hMe⟩ := Complex.exists_continuousOn_eqOn_exp_comp isSimplyConnected_D hD hmc
    (by rintro ⟨z,hz,h⟩; exact hmne z hz h)
  exact ⟨M,hMc,fun z hz => by rw [hm z]; congr 1; exact (hMe hz).symm⟩

/-- A continuous logarithm of one on an interval is constant. -/
theorem const_of_exp_eq_one {h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn h (Icc a b))
    (he : ∀ t ∈ Icc a b, Complex.exp (h t) = 1) : h a = h b := by
  let e : ℝ → ℝ := fun t => (h t).im/(2*π)
  have hpi := Real.pi_pos
  have hint : ∀ t ∈ Icc a b, ∃ n : ℤ, h t = n*(2*π*Complex.I) := fun t ht => Complex.exp_eq_one_iff.1 (he t ht)
  have him : ∀ t ∈ Icc a b, ∀ n : ℤ, h t = n*(2*π*Complex.I) → e t = n := by
    intro t _ n hn
    have h2 : (h t).im = n*(2*π) := by
      rw [hn]
      simp [Complex.mul_im]
    change (h t).im/(2*π) = n
    rw [h2]
    field_simp
  have hec : ContinuousOn e (Icc a b) := (Complex.continuous_im.comp_continuousOn hc).div_const _
  obtain ⟨n,hn⟩ := hint a ⟨le_rfl,hab⟩
  obtain ⟨k,hk⟩ := hint b ⟨hab,le_rfl⟩
  have hna := him a ⟨le_rfl,hab⟩ n hn
  have hkb := him b ⟨hab,le_rfl⟩ k hk
  have hnk : n = k := by
    by_contra hne
    have hgap : ∃ x : ℝ, x ∈ uIcc (n : ℝ) k ∧ ∀ j : ℤ, (j : ℝ) ≠ x := by
      rcases Ne.lt_or_gt hne with h1 | h1
      · have h2 : (n : ℝ)+1 ≤ k := by exact_mod_cast h1
        refine ⟨n+1/2,by rw [uIcc_of_le (by linarith)]; constructor <;> linarith,fun j hj => ?_⟩
        have h3 : (n : ℝ) < j := by linarith
        have h4 : (j : ℝ) < n+1 := by linarith
        have h3' : n < j := by exact_mod_cast h3
        have h4' : j < n+1 := by exact_mod_cast h4
        omega
      · have h2 : (k : ℝ)+1 ≤ n := by exact_mod_cast h1
        refine ⟨k+1/2,by rw [uIcc_of_ge (by linarith)]; constructor <;> linarith,fun j hj => ?_⟩
        have h3 : (k : ℝ) < j := by linarith
        have h4 : (j : ℝ) < k+1 := by linarith
        have h3' : k < j := by exact_mod_cast h3
        have h4' : j < k+1 := by exact_mod_cast h4
        omega
    obtain ⟨x,hx,hxj⟩ := hgap
    rw [←hna,←hkb] at hx
    have hsub := intermediate_value_uIcc (by rwa [uIcc_of_le hab]) hx
    obtain ⟨t,ht,htx⟩ := hsub
    rw [uIcc_of_le hab] at ht
    obtain ⟨j,hj⟩ := hint t ht
    exact hxj j ((him t ht j hj).symm.trans htx)
  rw [hn,hk,hnk]

/-- The boundary of a component of an open spherical region lies outside
that region. -/
theorem frontier_component_subset {O : Region} (hO : IsOpen O) (p : Sph) :
    frontier (connectedComponentIn O p) ⊆ Oᶜ := by
  intro y hy hyO
  have hU : IsOpen (connectedComponentIn O p) := hO.connectedComponentIn
  have hV : IsOpen (connectedComponentIn O y) := hO.connectedComponentIn
  have hyV : y ∈ connectedComponentIn O y := mem_connectedComponentIn hyO
  obtain ⟨z,hzV,hzU⟩ := mem_closure_iff.1 (frontier_subset_closure hy) _ hV hyV
  have he : connectedComponentIn O p = connectedComponentIn O y :=
    (connectedComponentIn_eq hzU).trans (connectedComponentIn_eq hzV).symm
  rw [hU.frontier_eq,he] at hy
  exact hy.2 hyV

/-- Simple lifts of the reciprocal radial rays at rational cuts give a
simple lift of the plane ray itself. -/
theorem injective_logLift {e : PlaneRay} (he : e.generated) (hne : ∀ t, e.η t ≠ 0)
    (hev : ∀ s : ℚ, (e.inward (s : ℝ)).W ∈ SimpleLiftEvent) {l : ℝ → ℂ} (hl : Continuous l)
    (hle : ∀ t, Complex.exp (l t) = e.η t) : Function.Injective l := by
  have hηc := N24_5.continuous_η_of_generated he
  have key (s t : ℝ) (hst : s < t) : l s ≠ l t := by
    intro hlst
    obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst.le) hηc.norm.continuousOn
    have hpos : 0 < ‖e.η u‖ := norm_pos_iff.2 (hne u)
    have hsmall : ∀ᶠ r in atBot, ‖e.η r‖ < ‖e.η u‖ := by
      have h := (he 0).1.norm
      rw [norm_zero] at h
      exact h.eventually (gt_mem_nhds hpos)
    obtain ⟨R,hR⟩ := eventually_atBot.1 hsmall
    obtain ⟨c,-,hc2⟩ := exists_rat_btwn (show min R s-1 < min R s by linarith)
    have hcR : (c : ℝ) < R := hc2.trans_le (min_le_left _ _)
    have hcs : (c : ℝ) < s := hc2.trans_le (min_le_right _ _)
    let W := (e.inward (c : ℝ)).W
    obtain ⟨hWc,hvalid,hlife⟩ := N29_1.inward_good_at he (c : ℝ)
    have hgen : ∀ v, diskGenerated W v := fun v => hvalid.2 v (by rw [hlife]; exact ENNReal.coe_lt_top)
    have htipc : Continuous (radialTip W) := by
      have h : {v : ℝ≥0 | (v : ℝ≥0∞) < (e.inward (c : ℝ)).life} = univ := by ext v; simp [hlife]
      exact continuousOn_univ.1 (h ▸ hvalid.1)
    have hf := (N24_5Ray.atTip_of_generated he (c : ℝ)).1
    have h0 := N24_5Ray.zero_mem_trace e (c : ℝ)
    have hstep (v : ℝ≥0) : e.inv (c : ℝ) (pt (radialTip W v)) = pt (e.η (c+v)) :=
      ((he (c+v)).2.2.2 (c : ℝ) (by linarith [v.coe_nonneg])).2.2.2 v le_rfl |>.2.1
    -- late tips are interior points of the reciprocal disk
    have hint (v : ℝ≥0) (hv : (c : ℝ)+v ∈ Icc s t) : radialTip W v ∈ D := by
      have hcl : radialTip W v ∈ closure D :=
        RadSew.radialInv_mem_closure hWc (hgen v).1 (RadSew.mem_closure_D_cis _)
      by_contra hD
      rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hcl
      have hn : ‖radialTip W v‖ = 1 := le_antisymm hcl (not_lt.1 fun h => hD (mem_ball_zero_iff.2 h))
      have hb := ArcNonconstancy.mapsTo_frontier hf.1
        (show pt (radialTip W v) ∈ unitCircle from ⟨_,mem_sphere_zero_iff_norm.2 hn,rfl⟩)
      rw [hstep v] at hb
      have hK : IsCompact (pt '' e.trace (c : ℝ)) := by
        rw [←N24_5Ray.image_arcFun e (c : ℝ)]
        exact (isCompact_Icc.image_of_continuousOn (N24_5Ray.continuousOn_arcFun he (c : ℝ))).image
          OnePoint.continuous_coe
      have hm : pt (e.η (c+v)) ∈ pt '' e.trace (c : ℝ) := by
        by_contra hn
        exact frontier_component_subset hK.isClosed.isOpen_compl _ hb hn
      obtain ⟨z,hz,hzv⟩ := hm
      have hzv' : z = e.η (c+v) := OnePoint.coe_injective hzv
      have hbig : ‖e.η u‖ ≤ ‖e.η (c+v)‖ := hmin hv
      rcases hz with hz | ⟨r,hr,hrz⟩
      · exact hne _ (hzv'.symm.trans hz)
      · have h1 := hR r (le_trans hr hcR.le)
        rw [hrz,hzv'] at h1
        exact (not_lt_of_ge hbig) h1
    have htipne (v : ℝ≥0) : radialTip W v ≠ 0 := by
      rw [←radialCoverTip_exp hWc (hgen v)]
      exact Complex.exp_ne_zero _
    obtain ⟨L,hLc,hLe⟩ : ∃ L : ℝ≥0 → ℂ, Continuous L ∧ ∀ v, Complex.exp (L v) = radialTip W v := by
      obtain ⟨L,hL,hLe⟩ := exists_logLift (f := fun x : ℝ => radialTip W x.toNNReal)
        (htipc.comp continuous_real_toNNReal) (fun x => htipne _)
      exact ⟨fun v => L v,hL.comp NNReal.continuous_coe,fun v => by rw [hLe,Real.toNNReal_coe]⟩
    have hLi := injective_of_mem hWc hgen hLc hLe (hev c)
    obtain ⟨M,hMc,hMe⟩ := exists_recip_log hf h0
    have hη (v : ℝ≥0) (hv : (c : ℝ)+v ∈ Icc s t) :
        (e.η (c+v))⁻¹ = radialTip W v*Complex.exp (M (radialTip W v)) := by
      rw [←hMe _ (hint v hv),N24_5Ray.recip_apply,hstep v]
      rfl
    let k : ℝ → ℝ≥0 := fun x => (x-c).toNNReal
    have hk (x : ℝ) (hx : x ∈ Icc s t) : (c : ℝ)+k x = x := by
      change (c : ℝ)+((x-c).toNNReal : ℝ) = x
      rw [Real.coe_toNNReal _ (by linarith [hx.1])]
      ring
    have hkc : Continuous k := continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
    let h : ℝ → ℂ := fun x => l x+L (k x)+M (radialTip W (k x))
    have hhc : ContinuousOn h (Icc s t) := (hl.add (hLc.comp hkc)).continuousOn.add
      (hMc.comp (htipc.comp hkc).continuousOn fun x hx => hint (k x) (by rw [hk x hx]; exact hx))
    have hh1 : ∀ x ∈ Icc s t, Complex.exp (h x) = 1 := by
      intro x hx
      have h1 := hη (k x) (by rw [hk x hx]; exact hx)
      rw [hk x hx] at h1
      change Complex.exp (l x+L (k x)+M (radialTip W (k x))) = 1
      rw [Complex.exp_add,Complex.exp_add,hle,hLe,mul_assoc,←h1,mul_inv_cancel₀ (hne x)]
    have hst' := const_of_exp_eq_one hst.le hhc hh1
    have hsI : s ∈ Icc s t := ⟨le_rfl,hst.le⟩
    have htI : t ∈ Icc s t := ⟨hst.le,le_rfl⟩
    have hηst : e.η s = e.η t := by rw [←hle s,←hle t,hlst]
    have htipst : radialTip W (k s) = radialTip W (k t) := by
      have hs := hstep (k s)
      have ht := hstep (k t)
      rw [hk s hsI] at hs
      rw [hk t htI] at ht
      have hDs := hint (k s) (by rw [hk s hsI]; exact hsI)
      have hDt := hint (k t) (by rw [hk t htI]; exact htI)
      exact OnePoint.coe_injective (hf.1.1.2.2.1.injOn ⟨_,hDs,rfl⟩ ⟨_,hDt,rfl⟩
        (hs.trans ((congrArg pt hηst).trans ht.symm)))
    have hLst : L (k s) = L (k t) := by
      change l s+L (k s)+M (radialTip W (k s)) = l t+L (k t)+M (radialTip W (k t)) at hst'
      rw [htipst,hlst] at hst'
      exact add_left_cancel (add_right_cancel hst')
    have hks := hk s hsI
    rw [hLi hLst,hk t htI] at hks
    exact hst.ne' hks
  intro s t h
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact (key s t h1 h).elim
  · exact h1
  · exact (key t s h1 h.symm).elim

/-- The whole-plane one-force path has a simple logarithmic lift up to every
capacity time, for every admissible force weight. -/
theorem ae_injective_logLift {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, e.generated ∧ (∀ t, e.η t ≠ 0) ∧
      ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ ∀ t, Complex.exp (l t) = e.η t := by
  have hP := N24_5.planeLaw_rayLaw hp
  filter_upwards [hP.2.1,ae_nonzero_rayLaw hp,ae_continuous_logLift hp,
    ae_inward_mem hp.2 hP measurableSet_simpleLiftEvent fun w x hx =>
      ae_mem_simpleLiftEvent (μ := -p.μ) (w := w) ⟨hp.1,hq⟩ hp.2 hx] with e he hn hl hev
  obtain ⟨l,hlc,hle⟩ := hl
  exact ⟨he.1,hn,l,hlc,injective_logLift he.1 hn hev hlc hle,hle⟩

end IGBlueprint.Lib.N23_1Fin
