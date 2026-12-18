import IGBlueprint.Lib.N4_6CommonPrefix
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N4_6GenuineBank

/-! A pair of cleared, identical incoming arcs has matched actual landing
ends arbitrarily near its terminal point. Both clocks are synchronized only
on the common incoming arc; their earlier histories can be different. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6MatchedLanding

open IGBlueprint IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.N4_6CommonPrefix
open IGBlueprint.Lib.N4_6GenuineBank IGBlueprint.Lib.N4_6ClearArc
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N2_8 IGBlueprint.Lib.N4_1

/-- The affine restriction of a proper clock orders its parameters. -/
theorem affine_preimage {u t : ℝ} (hut : u < t) {a b : unitInterval} {z : ℝ}
    (hz : z ∈ Ioo (u+(t-u)*(a : ℝ)) (u+(t-u)*(b : ℝ))) :
    ∃ θ ∈ Ioo a b, u+(t-u)*(θ : ℝ) = z := by
  have hpos : 0 < t-u := sub_pos.2 hut
  have h0 : u ≤ z := by nlinarith [a.2.1,hz.1]
  have h1 : z ≤ t := by nlinarith [b.2.2,hz.2]
  let θ : unitInterval := ⟨(z-u)/(t-u),div_nonneg (sub_nonneg.2 h0) hpos.le,
    (div_le_one hpos).2 (by linarith)⟩
  refine ⟨θ,⟨?_,?_⟩,?_⟩
  · change (a : ℝ) < (z-u)/(t-u)
    apply (lt_div_iff₀ hpos).2
    linarith [hz.1, mul_comm (a : ℝ) (t-u)]
  · change (z-u)/(t-u) < (b : ℝ)
    apply (div_lt_iff₀ hpos).2
    linarith [hz.2, mul_comm (b : ℝ) (t-u)]
  · change u+(t-u)*((z-u)/(t-u)) = z
    rw [mul_div_cancel₀ _ hpos.ne']
    ring

/-- The affine clock also covers the closed interval, including both ends. -/
theorem affine_preimage_closed {u t : ℝ} (hut : u < t) {a b : unitInterval} (hab : a ≤ b) {z : ℝ}
    (hz : z ∈ Icc (u+(t-u)*(a : ℝ)) (u+(t-u)*(b : ℝ))) :
    ∃ θ ∈ Icc a b, u+(t-u)*(θ : ℝ) = z := by
  rcases hz.1.eq_or_lt with he | he
  · exact ⟨a,⟨le_rfl,hab⟩,he⟩
  rcases hz.2.eq_or_lt with he' | he'
  · exact ⟨b,⟨hab,le_rfl⟩,he'.symm⟩
  obtain ⟨θ,hθ,heθ⟩ := affine_preimage hut ⟨he,he'⟩
  exact ⟨θ,Ioo_subset_Icc_self hθ,heθ⟩

/-- A continuous common incoming arc ending in an open neighborhood has a
nontrivial terminal interval contained in that neighborhood. -/
theorem tail_in_open {p : RawCurve} {O : Set Sph} (hO : IsOpen O) (h1 : p 1 ∈ O) :
    ∃ q : unitInterval, q < 1 ∧ ∀ θ ≥ q, p θ ∈ O := by
  have he : ∀ᶠ θ in 𝓝 (1 : unitInterval), p θ ∈ O := p.continuous.continuousAt.tendsto.eventually (hO.mem_nhds h1)
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.1 he
  let q : unitInterval := ⟨max (1-δ/2) 0,le_max_right _ _,max_le (by linarith) zero_le_one⟩
  have hq : q < 1 := by
    change max (1-δ/2) 0 < (1 : ℝ)
    exact max_lt (by linarith) zero_lt_one
  refine ⟨q,hq,fun θ hθ => hball ?_⟩
  change dist (θ : ℝ) 1 < δ
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 θ.2.2)]
  have h : 1-δ/2 ≤ (θ : ℝ) := (le_max_left _ _).trans hθ
  linarith

/-- In a terminal neighborhood of a common incoming arc, the first contact
following any interior visit is a genuine excursion end in both capacity
clocks. Its two stopped prefixes have identical physical pasts there. -/
theorem exists_matched_landing_with_tail {C : Cap} (hC : C.valid) {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) (hla : 0 < a.life) (hlb : 0 < b.life)
    (hsa : SimpleStage a) (hsb : SimpleStage b)
    {u t r q : ℝ} (hc : A.clear C a.path u t x) (hd : B.clear C b.path r q x)
    (he : A.piece C a.path u t = B.piece C b.path r q) :
    ∃ O : Set Sph, IsOpen O ∧ realPt x ∈ O ∧
      ∀ V : Set Sph, IsOpen V → realPt x ∈ V →
        ∃ y ∈ Ioo C.l C.r, realPt y ∈ O ∩ V ∧ ∃ i j : ℝ≥0,
          a.landingEnd A.w s v i ∧ b.landingEnd B.w s v j ∧
          pt (a.η i) = A.f (realPt y) ∧ pt (b.η j) = B.f (realPt y) ∧
          cl a i ≤ t ∧ cl b j ≤ q ∧
          (∀ z ∈ O ∩ closure (onSphere C.inside),
            A.f z ∈ (a.segment i).trace ↔ B.f z ∈ (b.segment j).trace) ∧
          (∀ τ ∈ Icc (cl a i) t, a.path.run τ ∈ A.neighborhood C ∧ InverseOn A.f (closure (onSphere C.inside)) (a.path.run τ) ∈
            (O ∩ V) ∩ closure (onSphere C.inside)) ∧
          (∀ τ ∈ Icc (cl b j) q, b.path.run τ ∈ B.neighborhood C ∧ InverseOn B.f (closure (onSphere C.inside)) (b.path.run τ) ∈
            (O ∩ V) ∩ closure (onSphere C.inside)) := by
  have hic := (injOn_run_before_end ha hWa ha0 hla hsa).mono
    (show Icc u t ⊆ Ico (0 : ℝ) 1 from fun z hz => ⟨hc.1.trans hz.1,hz.2.trans_lt hc.2.2.1⟩)
  have hid := (injOn_run_before_end hb hWb hb0 hlb hsb).mono
    (show Icc r q ⊆ Ico (0 : ℝ) 1 from fun z hz => ⟨hd.1.trans hz.1,hz.2.trans_lt hd.2.2.1⟩)
  obtain ⟨e,p,O₀,hO₀,hx₀,hp,hpast⟩ := common_prefix_neighborhood hC hA hB hx hc hd hic hid he
  obtain ⟨O₁,hO₁,hx₁,hgen⟩ := bank_neighborhood hC hx
  let O := O₀ ∩ O₁
  have hO : IsOpen O := hO₀.inter hO₁
  have hxO : realPt x ∈ O := ⟨hx₀,hx₁⟩
  refine ⟨O,hO,hxO,?_⟩
  intro V hV hxV
  have hp1 : p 1 = realPt x := by
    apply hA.2.2.1 (hp 1).1 (realPt_mem_closure hC (Ioo_subset_Icc_self hx))
    rw [(hp 1).2.1,show u+(t-u)*((1 : unitInterval) : ℝ) = t by change u+(t-u)*1 = t; ring,hc.2.2.2.1]
  obtain ⟨θ₀,hθ₀,hθtail⟩ := tail_in_open (hO.inter hV) (show p 1 ∈ O ∩ V by rw [hp1]; exact ⟨hxO,hxV⟩)
  have hpos : 0 < t-u := sub_pos.2 hc.2.1
  have hlow : 0 ≤ u+(t-u)*(θ₀ : ℝ) := add_nonneg hc.1 (mul_nonneg hpos.le θ₀.2.1)
  have hlt : u+(t-u)*(θ₀ : ℝ) < t := by nlinarith [show (θ₀ : ℝ) < 1 from hθ₀]
  obtain ⟨z,hz,hzH⟩ := exists_interior_clock ha hWa ha0 hla hsa hlow hlt hc.2.2.1
  obtain ⟨θ,hθ,hzθ⟩ := affine_preimage hc.2.1 (a := θ₀) (b := 1)
    (show z ∈ Ioo (u+(t-u)*(θ₀ : ℝ)) (u+(t-u)*((1 : unitInterval) : ℝ)) by
      have h1 : u+(t-u)*((1 : unitInterval) : ℝ) = t := by change u+(t-u)*1 = t; ring
      rwa [h1])
  have hθH : p θ ∈ onSphere C.inside := by
    rcases hgen _ ⟨(hθtail θ hθ.1.le).1.2,(hp θ).1⟩ with hH | ⟨y,hy,hy'⟩
    · exact hH
    · obtain ⟨w,hw,hwe,-⟩ := hA.2.2.2.2.2.2.2.2 y hy
      rw [← hzθ,← (hp θ).2.1,hy',hwe] at hzH
      obtain ⟨w',hw',he'⟩ := hzH
      have hEq : w' = (w : ℂ) := OnePoint.coe_injective he'
      rw [hEq] at hw'
      change 0 < (w : ℂ).im at hw'
      simp at hw'
  let K := Icc θ 1 ∩ p ⁻¹' (onSphere C.inside)ᶜ
  have hK : IsClosed K := isClosed_Icc.inter ((isOpen_onSphere C.inside).isClosed_compl.preimage p.continuous)
  have hKc : IsCompact K := hK.isCompact
  have h1K : (1 : unitInterval) ∈ K := by
    refine ⟨⟨θ.2.2,le_rfl⟩,?_⟩
    change p 1 ∉ onSphere C.inside
    rw [hp1]
    rintro ⟨w,hw,he'⟩
    have hw' : w = (x : ℂ) := OnePoint.coe_injective he'
    have hH := inside_le_hWin hC hw
    rw [hw'] at hH
    change 0 < (x : ℂ).im at hH
    simp at hH
  obtain ⟨η,hη,hmin⟩ := hKc.exists_isMinOn ⟨1,h1K⟩ continuous_id.continuousOn
  have hθη : θ < η := by
    refine lt_of_le_of_ne hη.1.1 ?_
    intro he'
    exact hη.2 (he' ▸ hθH)
  have hbetween (j : unitInterval) (hj : j ∈ Ioo θ η) : p j ∈ onSphere C.inside := by
    by_contra hN
    exact hj.2.not_ge (isMinOn_iff.1 hmin j ⟨⟨hj.1.le,hj.2.le.trans η.2.2⟩,hN⟩)
  have hηtail := hθtail η (hθ.1.trans hθη).le
  obtain ⟨y,hy,hpy⟩ := (hgen _ ⟨hηtail.1.2,(hp η).1⟩).resolve_left hη.2
  obtain ⟨w,hw,hwe,hwm,hwc⟩ := hA.2.2.2.2.2.2.2.2 y hy
  obtain ⟨w',hw',hwe',hwm',hwc'⟩ := hB.2.2.2.2.2.2.2.2 y hy
  let l := u+(t-u)*(θ : ℝ)
  let m := u+(t-u)*(η : ℝ)
  let l' := r+(q-r)*(e θ : ℝ)
  let m' := r+(q-r)*(e η : ℝ)
  have hm : m ≤ t := by dsimp [m]; nlinarith [η.2.2]
  have hm' : m' ≤ q := by dsimp [m']; nlinarith [(e η).2.2,hd.2.1]
  have hl : 0 ≤ l := add_nonneg hc.1 (mul_nonneg hpos.le θ.2.1)
  have hl' : 0 ≤ l' := add_nonneg hd.1 (mul_nonneg (sub_nonneg.2 hd.2.1.le) (e θ).2.1)
  have hlm : l < m := by
    dsimp [l,m]
    linarith [mul_lt_mul_of_pos_left (show (θ : ℝ) < (η : ℝ) from hθη) hpos]
  have hlm' : l' < m' := by
    dsimp [l',m']
    linarith [mul_lt_mul_of_pos_left (show (e θ : ℝ) < (e η : ℝ) from e.strictMono hθη) (sub_pos.2 hd.2.1)]
  have hmreal : a.path.run m = realPt w := by rw [← (hp η).2.1,hpy,hwe]
  have hmreal' : b.path.run m' = realPt w' := by rw [← (hp η).2.2,hpy,hwe']
  have hav (z : ℝ) (hz : z ∈ Ioo l m) : a.path.run z ∈ half := by
    obtain ⟨j,hj,hje⟩ := affine_preimage hc.2.1 hz
    rw [← hje,← (hp j).2.1]
    exact hA.2.2.2.1 (hbetween j hj)
  have hav' (z : ℝ) (hz : z ∈ Ioo l' m') : b.path.run z ∈ half := by
    obtain ⟨j,hj,hje⟩ := affine_preimage hd.2.1 hz
    have hji : e.symm j ∈ Ioo θ η := by
      refine ⟨?_,?_⟩
      · simpa only [e.symm_apply_apply] using e.symm.strictMono hj.1
      · simpa only [e.symm_apply_apply] using e.symm.strictMono hj.2
    rw [← hje,← e.apply_symm_apply j,← (hp (e.symm j)).2.2]
    exact hB.2.2.2.1 (hbetween _ hji)
  obtain ⟨i,hi,hend⟩ := landingEnd_of_clock ha hWa ha0 hla hsa hl hlm (hm.trans_lt hc.2.2.1) hmreal hw hwm hwc hav
  obtain ⟨j,hj,hend'⟩ := landingEnd_of_clock hb hWb hb0 hlb hsb hl' hlm' (hm'.trans_lt hd.2.2.1) hmreal' hw' hwm' hwc' hav'
  have hLa := clock_raw_pos_alive ha hWa ha0 hla
  have hLb := clock_raw_pos_alive hb hWb hb0 hlb
  have htip : pt (a.η i) = A.f (realPt y) := by rw [← run_cl_eq ha hLa,hi,hmreal,hwe]
  have htip' : pt (b.η j) = B.f (realPt y) := by rw [← run_cl_eq hb hLb,hj,hmreal',hwe']
  refine ⟨y,hy,?_,i,j,hend,hend',htip,htip',?_,?_,?_,?_,?_⟩
  · rw [← hpy]; exact hηtail
  · rw [hi]; exact hm
  · rw [hj]; exact hm'
  · intro z hz
    rw [segment_eq_part_alive ha hLa,segment_eq_part_alive hb hLb,hi,hj,
      N15_1.trace_part a.path le_rfl (hl.trans hlm.le) (hm.trans hc.2.2.1.le),
      N15_1.trace_part b.path le_rfl (hl'.trans hlm'.le) (hm'.trans hd.2.2.1.le)]
    exact hpast η z ⟨hz.1.1,hz.2⟩
  · intro τ hτ
    have hτ' : τ ∈ Icc m (u+(t-u)*((1 : unitInterval) : ℝ)) := by
      have he1 : u+(t-u)*((1 : unitInterval) : ℝ) = t := by change u+(t-u)*1 = t; ring
      rwa [he1,← hi]
    obtain ⟨k,hk,heK⟩ := affine_preimage_closed hc.2.1 (a := η) (b := 1) η.2.2 hτ'
    rw [← heK,← (hp k).2.1,inverse_left hA (hp k).1]
    exact ⟨⟨p k,(hp k).1,rfl⟩,hθtail k ((hθ.1.trans hθη).le.trans hk.1),(hp k).1⟩
  · intro τ hτ
    have hτ' : τ ∈ Icc m' (r+(q-r)*((1 : unitInterval) : ℝ)) := by
      have he1 : r+(q-r)*((1 : unitInterval) : ℝ) = q := by change r+(q-r)*1 = q; ring
      rwa [he1,← hj]
    obtain ⟨k,hk,heK⟩ := affine_preimage_closed hd.2.1 (a := e η) (b := 1) (e η).2.2 hτ'
    have hηk : η ≤ e.symm k := by simpa using e.symm.monotone hk.1
    rw [← heK,← e.apply_symm_apply k,← (hp (e.symm k)).2.2,inverse_left hB (hp (e.symm k)).1]
    exact ⟨⟨p (e.symm k),(hp _).1,rfl⟩,hθtail _ ((hθ.1.trans hθη).le.trans hηk),(hp _).1⟩

/-- The same matched landing conclusion when no tail observation is needed. -/
theorem exists_matched_landing {C : Cap} (hC : C.valid) {A B : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s) {x : ℝ} (hx : x ∈ Ioo C.l C.r)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (hWa : Continuous a.W) (hWb : Continuous b.W)
    (ha0 : a.W 0 = 0) (hb0 : b.W 0 = 0) (hla : 0 < a.life) (hlb : 0 < b.life)
    (hsa : SimpleStage a) (hsb : SimpleStage b)
    {u t r q : ℝ} (hc : A.clear C a.path u t x) (hd : B.clear C b.path r q x)
    (he : A.piece C a.path u t = B.piece C b.path r q) :
    ∃ O : Set Sph, IsOpen O ∧ realPt x ∈ O ∧
      ∀ V : Set Sph, IsOpen V → realPt x ∈ V →
        ∃ y ∈ Ioo C.l C.r, realPt y ∈ O ∩ V ∧ ∃ i j : ℝ≥0,
          a.landingEnd A.w s v i ∧ b.landingEnd B.w s v j ∧
          pt (a.η i) = A.f (realPt y) ∧ pt (b.η j) = B.f (realPt y) ∧
          cl a i ≤ t ∧ cl b j ≤ q ∧
          (∀ z ∈ O ∩ closure (onSphere C.inside),
            A.f z ∈ (a.segment i).trace ↔ B.f z ∈ (b.segment j).trace) := by
  obtain ⟨O,hO,hxO,h⟩ := exists_matched_landing_with_tail hC hA hB hx ha hb hWa hWb ha0 hb0 hla hlb hsa hsb hc hd he
  refine ⟨O,hO,hxO,?_⟩
  intro V hV hxV
  obtain ⟨y,hy,hyOV,i,j,hi,hj,htip,htip',hcA,hcB,hpast,-,-⟩ := h V hV hxV
  exact ⟨y,hy,hyOV,i,j,hi,hj,htip,htip',hcA,hcB,hpast⟩

end IGBlueprint.Lib.N4_6MatchedLanding
