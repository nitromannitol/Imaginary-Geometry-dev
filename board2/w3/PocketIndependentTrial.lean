import IGBlueprint.Walk
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N4_5G
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N5_2PocketMatch
import IGBlueprint.Lib.N5_2FieldMatch
import IGBlueprint.Lib.N5_2PocketBuffer
import IGBlueprint.Lib.N5_2PocketReady
import IGBlueprint.Lib.N5_2PocketDeath


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint

/-! These directed real-ray facts use the frozen `alongRay` directly.
Their elementary proofs follow N14_1Between, N14_1GraphAgreement
and N6_3Open without importing the unrelated late-node closures. -/


theorem ray_abs_sign (s : Side) : |s.sign| = 1 := by cases s <;> simp [Side.sign]

theorem tendsto_rayFormula_one (s : Side) : Tendsto ((fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole)) (𝓝[<] 1) (𝓝 pole) := by
  have h := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h
  have h1 : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
    have ha : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto (1 : ℝ)
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show (0 : ℝ) < 1 - t
        have : t < 1 := ht
        linarith
    have hb := (tendsto_inv_nhdsGT_zero.comp ha)
    have hc : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto 1)
    have := hc.pos_mul_atTop one_pos hb
    refine this.congr fun t => ?_
    simp [div_eq_mul_inv]
  have h2 : Tendsto (fun t : ℝ => ((s.sign * t / (1 - t) : ℝ) : ℂ)) (𝓝[<] 1)
      (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_abs_atTop_atTop.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, abs_mul,
      ray_abs_sign, one_mul]
  refine (h.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t < 1 := ht
  simp only [Function.comp_apply, if_pos this]
  rfl

theorem continuousOn_rayFormula (s : Side) : ContinuousOn ((fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole)) unitInterval := by
  intro t ht
  rcases ht.2.lt_or_eq with h | rfl
  · have hev : (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) =ᶠ[𝓝 t] fun u => realPt (s.sign * u / (1 - u)) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      simp only [if_pos (show u < 1 from hu)]
    refine (ContinuousAt.congr ?_ hev.symm).continuousWithinAt
    refine (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.comp ?_
    exact ((continuous_const.mul continuous_id).continuousAt).div
      (continuous_const.sub continuous_id).continuousAt (by linarith)
  · have hv : (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) 1 = pole := by simp []
    rw [ContinuousWithinAt, if_neg (lt_irrefl (1:ℝ))]
    have hle : 𝓝[unitInterval] (1 : ℝ) ≤ 𝓝[<] 1 ⊔ pure 1 := by
      rw [← nhdsWithin_singleton, ← nhdsWithin_union]
      exact nhdsWithin_mono _ fun u hu => by
        rcases hu.2.lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr h
    refine (tendsto_sup.2 ⟨tendsto_rayFormula_one s, ?_⟩).mono_left hle
    rw [tendsto_pure_left]
    intro V hV
    rw [if_neg (lt_irrefl (1:ℝ))]
    exact mem_of_mem_nhds hV

theorem rayFormula_lt (s : Side) {t : ℝ} (ht : t < 1) : (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) t = realPt (s.sign * t / (1 - t)) := by
  simp [ht]

theorem ray_formula_injective (s : Side) :
    Function.Injective (N1_1.rawOf (continuousOn_rayFormula s)) := by
  intro u v he
  have he' : (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) u = (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) v := he
  have key : ∀ a b : ℝ, a < 1 → b < 1 → s.sign * a / (1 - a) = s.sign * b / (1 - b) → a = b := by
    intro a b ha hb hab
    have h1 : 0 < 1 - a := by linarith
    have h2 : 0 < 1 - b := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hab
    have hs := N4_5G.sign_ne s
    have : a * (1 - b) = b * (1 - a) := by
      have := mul_left_cancel₀ hs (by linarith [hab] : s.sign * (a * (1 - b)) = s.sign * (b * (1 - a)))
      exact this
    linarith
  apply Subtype.ext
  rcases (u.2.2).lt_or_eq with hu | hu <;> rcases (v.2.2).lt_or_eq with hv | hv
  · rw [rayFormula_lt s hu, rayFormula_lt s hv] at he'
    exact key _ _ hu hv (Complex.ofReal_injective (OnePoint.coe_injective he'))
  · rw [rayFormula_lt s hu, show (v : ℝ) = 1 from hv] at he'
    simp [] at he'
    exact absurd he' (OnePoint.coe_ne_infty _)
  · rw [rayFormula_lt s hv, show (u : ℝ) = 1 from hu] at he'
    simp [] at he'
    exact absurd he'.symm (OnePoint.coe_ne_infty _)
  · rw [hu, hv]

theorem ray_along_eq (s : Side) :
    alongRay s = Curve.ofRaw (N1_1.rawOf (continuousOn_rayFormula s)) :=
  N1_1.ofFun_eq_rawOf (continuousOn_rayFormula s)

theorem ray_along_start (s : Side) : (alongRay s).start = pt 0 := by
  rw [ray_along_eq, N4_3Rep.start_ofRaw]
  show (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) 0 = pt 0
  rw [rayFormula_lt s zero_lt_one]
  simp [realPt]

theorem ray_along_finish (s : Side) : (alongRay s).finish = pole := by
  rw [ray_along_eq, N4_3Rep.finish_ofRaw]
  show (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) 1 = pole
  simp []

theorem ray_along_openTrace (s : Side) : (alongRay s).openTrace = s.physicalRay := by
  rw [ray_along_eq, N4_5B.openTrace_ofRaw (ray_formula_injective s)]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    show (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) t ∈ _
    rw [rayFormula_lt s ht.2]
    refine ⟨_, ?_, rfl⟩
    show 0 < s.sign * (s.sign * t / (1 - t))
    rw [← mul_div_assoc, ← mul_assoc, N4_5G.sign_sq, one_mul]
    exact div_pos ht.1 (by linarith [ht.2])
  · rintro ⟨y, hy, rfl⟩
    have hy' : 0 < s.sign * y := hy
    set a := s.sign * y with ha
    refine ⟨⟨a / (1 + a), ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩⟩,
      ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩, ?_⟩
    show (fun t : ℝ => if t < 1 then realPt (s.sign * t / (1 - t)) else pole) (a / (1 + a)) = realPt y
    rw [rayFormula_lt s ((div_lt_one (by linarith)).2 (by linarith))]
    congr 2
    have h1 : (1 : ℝ) - a / (1 + a) = 1 / (1 + a) := by field_simp; ring
    rw [h1, mul_div_assoc, div_div_div_cancel_right₀ (by linarith : (1 + a) ≠ 0), div_one, ha,
      ← mul_assoc, N4_5G.sign_sq, one_mul]

theorem normalized_prefix_run {c : Curve} {b u : ℝ} (hb : b ∈ unitInterval) (hu : u ∈ unitInterval) :
    (c.part 0 b).run u = c.run (b*u) := by
  let U : unitInterval := ⟨u,hu⟩
  let B : unitInterval := ⟨b,hb⟩
  change (c.part 0 b).run (U : ℝ) = c.run ((N1_1.scaleI B U : unitInterval) : ℝ)
  rw [N1_2.run_eq_rep (c.part 0 b) U,N1_1.rep_part c hb,N1_2.run_eq_rep]
  rfl

theorem trace_open_or_endpoint (c : Curve) : c.trace ⊆ c.openTrace ∪ {c.start, c.finish} := by
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact Or.inr (Or.inl (by rw [← h0]; rfl))
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact Or.inr (Or.inr (by rw [h1]; rfl))
  · exact Or.inl ⟨t, ⟨h0, h1⟩, rfl⟩


end IGBlueprint.Lib.N5_2


set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L IGBlueprint.Lib.N5_3

/-- Every valid physical comparison nest buffered inside the same
genuine pocket has matching boundary readings and identical pulled
observations, for each realization of the holder field. -/
theorem safe_comparison {k u v θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) {N : Nest} (hN : N.valid) {x : ℝ}
    (hx : x∈p.side.ray) (h0 : p.chart (realPt x)=realPt (v-u))
    (hsafe : MapsTo (translate ((v-u:ℝ):ℂ)) (closure (onSphere N.outer.inside)) (onSphere p.dom∪p.base))
    (hw : ((wordSteps k (pocketWord p (b.word k u θ) (-2))).word k x 0).ready) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let f := InverseOn p.chart (closure half)
    let A : Launch := ⟨b.word k v θ,id,fun _=>0⟩
    let B : Launch := ⟨d.word k x 0,embedAt f (v-u) x,fun z=> -p.arg (localCoord f (z+(v-u:ℝ)))⟩
    B.valid N ∧ A.matchesOn N k B ∧ ∀ H₀ : HField,
      B.localField N k (pullAdd hWin (fun z=>z+x) (fun _=>0) (p.inPocket k H₀)) =
      A.localField N k (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) H₀) := by
  intro d f A B
  let y := v-u
  have hB : B.valid N := pocket_inverse_launch hp hN hw h0 hsafe
  have hOpen (z : ℂ) (hz : z∈points N.outer.inside) : z+y∈points p.dom := by
    have hn := hsafe (subset_closure (show pt z∈onSphere N.outer.inside from ⟨_,hz,rfl⟩))
    change pt (z+y)∈onSphere p.dom∪p.base at hn
    rcases hn with hn|hn
    · obtain ⟨a,ha,he⟩ := hn
      exact OnePoint.coe_injective he ▸ ha
    · obtain ⟨r,_,he⟩ := hp.2.2.2.2.2.1 hn
      have hh : 0<(z+y).im := add_real_mem (inside_le_hWin hN.2.2.1 hz) y
      rw [←OnePoint.coe_injective he] at hh
      simp at hh
  have hflat (r : ℝ) (hr : r∈N.outer.flat) : realPt (r+v-u)∈p.base := by
    have hn := hsafe (realPt_mem_closure hN.2.2.1 hr)
    have he : translate (y:ℂ) (realPt r)=realPt (r+v-u) := by
      change pt ((r:ℂ)+y)=pt (((r+v-u:ℝ)):ℂ)
      rw [show r+v-u=r+y by dsimp [y]; ring,ofReal_add]
    rw [he] at hn
    rcases hn with hd|hb
    · exact ((N4_5B.realPt_mem_frontier _).2 (N6_6Region.dom_in hp hd).1).elim
    · exact hb
  have hOpen' : ∀ z∈points N.outer.inside,z+(↑v-↑u)∈points p.dom := by
    intro z hz
    simpa only [y,Complex.ofReal_sub] using hOpen z hz
  have hmatch := pocket_launch_matches (θ := θ) (N := N) hk hb hp hx h0 hOpen' hflat
  refine ⟨hB,?_,?_⟩
  · change (⟨b.word k v θ,id,fun _=>0⟩ : Launch).matchesOn N k
      ⟨d.word k x 0,embedAt f (v-u) x,fun z=> -p.arg (localCoord f (z+(v-u:ℝ)))⟩
    simpa only [Complex.ofReal_sub] using hmatch
  intro H₀
  let W := N.middle.inside
  let g := localCoord B.embed
  obtain ⟨hfd,hfm,hfi,_,_⟩ := N4_5J.pocket_facts hp
  obtain ⟨hgm,hgf,hfg,_,_⟩ := pocket_inverse_facts hp
  have hF : MapsTo f (onSphere p.dom) half := by
    intro z hz
    rw [←N9_8.image_half hp] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    rw [show f (p.chart a)=a from N6_6Branch.inverse_at hp (subset_closure ha)]
    exact ha
  have hsub := middle_subset_outer hN
  have hshift (z : ℂ) (hz : z∈points W) : g z+x=localCoord f (z+y) := by
    change localCoord (embedAt f y x) z+x=localCoord f (z+y)
    rw [localCoord_embedAt_on hF y x (hOpen _ (hsub hz)),sub_add_cancel]
  have hG : MapsTo g (points W) H := by
    intro z hz
    have h := hB.2.2.2.2.1 (show pt z∈onSphere N.outer.inside from ⟨_,hsub hz,rfl⟩)
    obtain ⟨a,ha,he⟩ := h
    change value (B.embed (pt z))∈H
    rw [←he]
    exact ha
  have hBarg : Lift (points W) g B.arg := ⟨hB.2.2.2.2.2.2.2.1.1.mono hsub,
    fun z hz=>hB.2.2.2.2.2.2.2.1.2 z (hsub hz)⟩
  change coordField W g B.arg (chi k) (pullAdd hWin (fun z=>z+x) (fun _=>0) (p.inPocket k H₀)) = _
  exact common_pocket_field (inside_le_hWin hN.2.1) hfd hfi hfm hp.2.2.2.2.2.2.2.2.2.1
    (hB.2.2.2.2.2.2.1.mono hsub) ((injOn_localCoord hB).mono hsub) hG hBarg
    (fun z hz=>by rw [hshift z hz]; exact hfg (hOpen z (hsub hz)))
    (fun z hz=>by rw [hshift z hz]; change p.arg (localCoord f (z+y)) + -p.arg (localCoord f (z+y))=0; exact add_neg_cancel _) H₀

end IGBlueprint.Lib.N5_2


set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L
open QuantumZipper (Hbar)

/-- The countable physical family contains a suitable buffer for every
compact prefix in any eligible pocket, with no dependence of the
family itself on that holder. -/
theorem select_pocket_buffer {Fset : Set {N : Nest // N.valid}}
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    {p : Pocket} {c : Curve} (hp : p.ofChord c) {x y : ℝ} (hx : x∈p.side.ray)
    (h0 : p.chart (realPt x)=realPt y) {K : Set ℂ} (hK : IsCompact K) (hKH : K⊆Hbar)
    (hbase : ∀ z∈K,z.im=0 → z.re+x∈p.side.ray) :
    let F := embedAt p.chart x y
    ∃ N∈Fset,F '' (pt '' K)⊆closure (onSphere N.val.inner.inside)\N.val.inner.edge.trace ∧
      MapsTo (translate (y:ℂ)) (closure (onSphere N.val.outer.inside)) (onSphere p.dom∪p.base) := by
  intro F
  obtain ⟨D,hD,hKD,hSafe⟩ := exists_physical_buffer hp hx h0 hK hKH hbase
  let L := F '' (pt '' K)
  let V : Set (closure half) := {z|translate (y:ℂ) z.val∈onSphere p.dom∪p.base}
  let J : Set (closure half) := Subtype.val ⁻¹' L
  have hKhalf : pt '' K⊆closure half := by
    rintro _ ⟨z,hz,rfl⟩
    exact N4_5.pt_mem_closure_half (hKH hz)
  have hFc : ContinuousOn F (closure half) :=
    (N5_2.continuous_translate (-(y:ℂ))).comp_continuousOn ((pocket_chart hp).1.comp
      (N5_2.continuous_translate (x:ℂ)).continuousOn (translate_closure (by simp)))
  have hL : IsCompact L := (hK.image OnePoint.continuous_coe).image_of_continuousOn (hFc.mono hKhalf)
  haveI : CompactSpace (closure half : Set Sph) := isCompact_iff_compactSpace.1 (isClosed_closure.isCompact)
  have hJ : IsCompact J := (hL.isClosed.preimage continuous_subtype_val).isCompact
  have hV : IsOpen V := translated_safe_open hp y
  have hD' : closure (onSphere D.inner.inside)⊆closure half := closure_mono (fun z hz=>by
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨w,inside_le_hWin hD.1 hw,rfl⟩)
  have hI : J⊆innerRelative D := fun z hz=>innerRelative_of_mem hD (hKD hz).1 (hKD hz).2
  have hO : outerRelative D⊆V := fun z hz=>hSafe hz
  obtain ⟨N,hN,hJN,hNV⟩ := hF ⟨D,hD⟩ J V hJ hV hI hO
  refine ⟨N,hN,?_,?_⟩
  · intro z hz
    have hzh : z∈closure half := hD' (hKD hz).1
    have he := hJN (show (⟨z,hzh⟩:closure half)∈J from hz)
    have h : (⟨z,hzh⟩:closure half)∈Subtype.val ⁻¹' closure (onSphere N.val.inner.inside) := interior_subset he.1
    exact ⟨h,he.2⟩
  · intro z hz
    have hzh : z∈closure half := closure_mono (fun z hz=>by
      obtain ⟨w,hw,rfl⟩ := hz
      exact ⟨w,inside_le_hWin N.property.2.2.1 hw,rfl⟩) hz
    exact hNV (show (⟨z,hzh⟩:closure half)∈outerRelative N.val from hz)

end IGBlueprint.Lib.N5_2


set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N5_3

private theorem finite_eventually_avoid {S : Set ℝ} (hS : S.Finite) {a b : ℝ} (hb : b≠0) :
    ∀ᶠ r in atTop,a+b*r∉S := by
  have hI : Function.Injective (fun r : ℝ=>a+b*r) := fun r t he=>mul_left_cancel₀ hb (add_left_cancel he)
  obtain ⟨M,hM⟩ := (hS.preimage hI.injOn).bddAbove
  filter_upwards [eventually_gt_atTop M] with r hr
  exact fun h=>hr.not_ge (hM h)

/-- At large radius the cumulative is the full finite weight. -/
theorem eventually_cum_total (w : Word) (s : Side) : ∀ᶠ r in atTop,w.cum s r=w.total s := by
  let M := ∑ i : Fin (w.atSide s).length, |((w.atSide s).get i).1|
  filter_upwards [eventually_ge_atTop M] with r hr
  unfold Word.cum Word.total
  apply Finset.sum_congr rfl
  intro i hi
  exact if_pos ((Finset.single_le_sum (f := fun j : Fin (w.atSide s).length=>|((w.atSide s).get j).1|)
    (fun j _=>abs_nonneg _) hi).trans hr)

/-- At sufficiently far genuine boundary points, the recentered word's
height is exactly its total-weight height. -/
theorem eventual_total_height {k : ℝ} (hk : 0<k) {d : Steps} (hd : d.valid) (x : ℝ) (s : Side) :
    ∀ᶠ r in atTop,d.value (x+s.sign*r)=s.sign*lam k*(1+(d.word k x 0).total s) := by
  let w := d.word k x 0
  have hw := word_ordered d k x 0
  have hsign : s.sign≠0 := by cases s <;> simp [Side.sign]
  filter_upwards [eventually_cum_total w s,eventually_gt_atTop (0:ℝ),
    finite_eventually_avoid (marks_finite w) (a := 0) hsign,
    finite_eventually_avoid d.changes.finite_toSet (a := x) hsign] with r htot hr hm hdJ
  have hm' : s.sign*r∉w.marks := by simpa using hm
  have hs0 : s.sign*r≠0 := mul_ne_zero hsign hr.ne'
  have he := heights_flowWord hk hd x 0 (s.sign*r) hs0 (by simpa [add_comm] using hdJ)
  rw [zero_mul,add_zero,show s.sign*r+x=x+s.sign*r by ring] at he
  cases s with
  | left =>
    change w.heights k (-1*r)=d.value (x+(-1)*r) at he
    change d.value (x+(-1)*r)=(-1)*lam k*(1+w.total .left)
    rw [←he,heights_left (w := w) hw k (x := -1*r) (by linarith) (fun i hi=>hm' (Or.inr (Or.inl ⟨i,hi⟩)))]
    simp only [Side.sign,neg_one_mul,abs_neg,abs_of_pos hr]
    rw [htot]
  | right =>
    change w.heights k (1*r)=d.value (x+1*r) at he
    change d.value (x+1*r)=1*lam k*(1+w.total .right)
    rw [←he,heights_right hw k (by positivity)]
    simp only [Side.sign,one_mul]
    rw [htot]

/-- The total on the opposite bank is exactly minus two, while the
far genuine total is legal if the finite physical closing endpoint
has an admissible reading in the original continuation's angle. -/
theorem pocket_totals {k u θ : ℝ} (hk : 0<k) {b : Steps} (hb : b.valid)
    {c : Curve} {p : Pocket} (hp : p.ofChord c) {x e : ℝ} (hx : x∈p.side.ray)
    (he : p.exit=realPt e) (heJ : e+u∉b.changes)
    (hHeight : -lam k<p.side.sign*(b.value (e+u)+θ*QuantumZipper.chiC k)) :
    let d := wordSteps k (pocketWord p (b.word k u θ) (-2))
    let w := d.word k x 0
    w.total p.side.opp= -2 ∧ -2<w.total p.side := by
  intro d w
  have hsign : p.side.sign≠0 := by cases p.side <;> simp [Side.sign]
  have hsgn : p.side.sign*p.side.sign=1 := N6_6.sign_mul_self _
  have hlam := lam_pos hk
  have htail : Tendsto (fun r : ℝ=>p.atReal (x+p.side.sign*r)+u) atTop (𝓝 (e+u)) := by
    have h := (N4_5ZE.tendsto_exit hp).comp (tendsto_atTop_add_const_right _ (p.side.sign*x) tendsto_id)
    have h' : Tendsto (fun r : ℝ=>p.chart (realPt (x+p.side.sign*r))) atTop (𝓝 (realPt e)) := by
      rw [he] at h
      apply h.congr'
      filter_upwards with r
      have harg : p.side.sign*(r+p.side.sign*x)=x+p.side.sign*r := by
        rw [mul_add,←mul_assoc,hsgn,one_mul]
        ring
      change p.chart (realPt (p.side.sign*(r+p.side.sign*x)))=p.chart (realPt (x+p.side.sign*r))
      rw [harg]
    have h'' := (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty (e:ℂ)))).tendsto.comp h'
    exact h''.add_const u
  have hVal : ∀ᶠ r in atTop, b.value (p.atReal (x+p.side.sign*r)+u)=b.value (e+u) := htail (hb _ heJ)
  obtain ⟨S,hS,hread⟩ := pocket_height_read (u := u) (v := u) (θ := θ) hk hb hp
  have hgood : ∀ᶠ r in atTop, x+p.side.sign*r∈p.side.ray := by
    filter_upwards [eventually_gt_atTop (-(p.side.sign*x))] with r hr
    change 0<p.side.sign*(x+p.side.sign*r)
    rw [mul_add,←mul_assoc,hsgn,one_mul]
    linarith
  have hfar : -2<w.total p.side := by
    obtain ⟨r,ht,hv,hr,ha⟩ := (eventual_total_height (d := d) hk (wordSteps_valid k _) x p.side).and (hVal.and (hgood.and (finite_eventually_avoid hS (a := x) hsign))) |>.exists
    have hdv := (hread _ hr ha).2.2.2
    rw [ht,hv] at hdv
    have hh := congrArg (fun z=>p.side.sign*z) hdv
    rw [show p.side.sign*(p.side.sign*lam k)=lam k by rw [←mul_assoc,hsgn,one_mul]] at hh
    by_contra hn
    have hnn : 0≤-(w.total p.side+2) := by linarith
    nlinarith [mul_nonneg hlam.le hnn]
  refine ⟨?_,hfar⟩
  have hOpp : ∀ᶠ r in atTop,x+p.side.opp.sign*r∈p.side.opp.ray := by
    filter_upwards [eventually_gt_atTop (-(p.side.opp.sign*x))] with r hr
    change 0<p.side.opp.sign*(x+p.side.opp.sign*r)
    rw [mul_add,←mul_assoc,N6_6.sign_mul_self,one_mul]
    linarith
  obtain ⟨r,hr,hopp⟩ := ((eventual_total_height (d := d) hk (wordSteps_valid k _) x p.side.opp).and hOpp).exists
  let z := x+p.side.opp.sign*r
  have hz : z∉p.changes (b.word k u θ) := by
    have hsg := N6_6.opp_sign p.side
    have h : 0<p.side.opp.sign*z := hopp
    have hn : z∉p.side.ray := by intro hy; change 0<p.side.sign*z at hy; rw [hsg,neg_mul] at h; linarith
    have hz0 : z≠0 := by intro he; rw [he,mul_zero] at h; linarith
    simp only [Pocket.changes,mem_insert_iff,mem_setOf_eq,hz0,hn,false_and,or_false,not_false_eq_true]
  have hh : d.value z=p.side.sign*lam k := by
    change (pocketWord p (b.word k u θ) (-2)).heights k z=_
    rw [pocketWord_heights_eqOn (word_ordered b k u θ) hp hz,Pocket.pocketHeights]
    have hn : z∉p.side.ray := by
      intro hz'; change 0<p.side.sign*z at hz'
      change 0<p.side.opp.sign*z at hopp
      rw [N6_6.opp_sign,neg_mul] at hopp
      linarith
    rw [if_neg hn]
  change d.value z=p.side.opp.sign*lam k*(1+w.total p.side.opp) at hr
  rw [hh,N6_6.opp_sign] at hr
  have hh' : lam k= -lam k*(1+w.total p.side.opp) := by
    calc
      lam k=p.side.sign*(p.side.sign*lam k) := by rw [←mul_assoc,hsgn,one_mul]
      _=p.side.sign*(-p.side.sign*lam k*(1+w.total p.side.opp)) := congrArg (fun z=>p.side.sign*z) hr
      _= -(p.side.sign*p.side.sign)*lam k*(1+w.total p.side.opp) := by ring
      _= -lam k*(1+w.total p.side.opp) := by rw [hsgn]; ring
  nlinarith [mul_pos hlam (show 0<(1:ℝ) from zero_lt_one)]

end IGBlueprint.Lib.N5_2
