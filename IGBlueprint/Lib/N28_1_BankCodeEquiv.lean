import IGBlueprint.Lib.N28_1_BankTests
import IGBlueprint.Lib.N28_1_BankMirror
import IGBlueprint.Lib.N28_1_NoLaunchReturn

/-! Exact equivalence of the countable bank tests and the geometric
bank conclusion on generated paths with no return to the launch. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1BankCodeEquiv
open N23_1 N28_1BankTests N28_1BankOutcome N28_1BankState N28_1TipCode N28_1InvRead

/-- A full turn does not move a circle point. -/
private theorem cis_add_turns (x : ℝ) (k : ℤ) : cis (x + k • (2 * π)) = cis x := by
  rw [cis, cis, zsmul_eq_mul]
  push_cast
  rw [add_mul, Complex.exp_add,
    show (k : ℂ) * (2 * π) * Complex.I = k * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every circle point other than `cis α` is `cis s` for one `s` in the next open turn. -/
private theorem cis_in_next_turn (α : ℝ) {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ cis α) :
    ∃ s ∈ Ioo α (α + 2 * π), cis s = w := by
  set s := toIcoMod Real.two_pi_pos α (Complex.arg w)
  have hs := toIcoMod_mem_Ico Real.two_pi_pos α (Complex.arg w)
  have hsw : cis s = w := by
    have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos α (Complex.arg w)
    have ha : cis (Complex.arg w) = w := by
      rw [cis]
      have h1 := Complex.norm_mul_exp_arg_mul_I w
      rwa [hw, Complex.ofReal_one, one_mul] at h1
    rw [← cis_add_turns s (toIcoDiv Real.two_pi_pos α (Complex.arg w)), h, ha]
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => hne ?_, hs.2⟩, hsw⟩
  rw [← hsw, h]

/-- Interior angles are unique in one oriented turn of the circle. -/
theorem anglePt_injOn (e : Side) (W : Angle) : InjOn (anglePt e W) (Ioo 0 (2*π)) := by
  intro u hu v hv he
  have h (a b : ℝ) (ha : a∈Ioo 0 (2*π)) (hb : b∈Ioo 0 (2*π)) (hab : a≤b)
      (heq : anglePt e W a=anglePt e W b) : a=b := by
    cases e with
    | right =>
      simp only [anglePt,Side.sign,one_mul] at heq
      have h' := cis_eq_of_single_turn (show W 0+a≤W 0+b by linarith) (by linarith [ha.1,hb.2]) heq
      rcases h' with h'|h' <;> linarith [ha.1,hb.2]
    | left =>
      simp only [anglePt,Side.sign,neg_mul,one_mul] at heq
      have h' := cis_eq_of_single_turn (show W 0+ -b≤W 0+ -a by linarith) (by linarith [ha.1,hb.2]) heq.symm
      rcases h' with h'|h' <;> linarith [ha.1,hb.2]
  rcases le_total u v with huv|hvu
  · exact h u v hu hv huv he
  · exact (h v u hv hu hvu he.symm).symm

/-- Every nonlaunch circle point has a unique interior coordinate in the
oriented turn, with existence furnished by the circle parametrization. -/
theorem anglePt_exists (e : Side) (W : Angle) {z : ℂ} (hz : z∈circle) (hne : z≠cis (W 0)) :
    ∃ u∈Ioo 0 (2*π),anglePt e W u=z := by
  cases e with
  | right =>
    obtain ⟨u,hu,he⟩ := cis_in_next_turn (W 0) (mem_sphere_zero_iff_norm.1 hz) hne
    refine ⟨u-W 0,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
    change cis (W 0+Side.right.sign*(u-W 0))=z
    rw [show W 0+Side.right.sign*(u-W 0)=u by simp [Side.sign]]
    exact he
  | left =>
    have hne' : z≠cis (W 0-2*π) := by rwa [show W 0-2*π=W 0-2*π*(1:ℤ) by norm_num,N21_1.cis_sub_int]
    obtain ⟨u,hu,he⟩ := cis_in_next_turn (W 0-2*π) (mem_sphere_zero_iff_norm.1 hz) hne'
    refine ⟨W 0-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,?_⟩
    change cis (W 0+Side.left.sign*(W 0-u))=z
    rw [show W 0+Side.left.sign*(W 0-u)=u by simp [Side.sign]]
    exact he

theorem closure_dense_inv {W : Angle} {T : ℝ≥0} (hg : diskGenerated W T) :
    closure (radialInv W T '' denseDisk)=closure (radialDomain W T) := by
  have hsub : denseDisk⊆D := inter_subset_right
  have hD : radialInv W T '' denseDisk⊆radialDomain W T := by
    rintro _ ⟨z,hz,rfl⟩
    exact hg.2.2.1.mapsTo (hsub hz)
  refine subset_antisymm (closure_mono hD) (closure_minimal ?_ isClosed_closure)
  rw [←hg.2.2.1.image_eq]
  rintro _ ⟨z,hz,rfl⟩
  have hdense : Dense N20_1Z.Sd := (TopologicalSpace.exists_countable_dense ℂ).choose_spec.2
  have hz' : z∈closure denseDisk := by
    have h := hdense.open_subset_closure_inter (isOpen_ball (x:=(0:ℂ)) (ε:=(1:ℝ))) hz
    rw [inter_comm] at h
    exact h
  exact ((hg.1 z (subset_closure hz)).mono (hsub.trans subset_closure)).mem_closure_image hz'

/-- The geometric bank with a slightly reduced rational length passes
all three countable tests. -/
theorem bankCode_of_outcome {W : Angle} {T : ℝ≥0} {e : Side} (hW : Continuous W)
    (hg : ∀ t,diskGenerated W t) (hc : Continuous (radialTip W)) (h : BankOutcome W e T) : W∈BankCode e T := by
  obtain ⟨ε,hε,hB,c,hcm,hC⟩ := h
  obtain ⟨d,hd0,hdε⟩ := exists_rat_btwn hε.1
  have hd : (d:ℝ)∈Ioo 0 (2*π) := ⟨hd0,hdε.trans hε.2⟩
  have hcode := tipCode_eq hW hc hg
  refine ⟨d,hd,?_,?_,?_⟩
  · intro v hv n
    have hcl := (hB v ⟨hv.1,hv.2.trans hdε⟩).1
    rw [←closure_dense_inv (hg T)] at hcl
    obtain ⟨z,⟨z',hz',rfl⟩,hnear⟩ := Metric.mem_closure_iff.1 hcl (1/((n:ℝ)+1)) (by positivity)
    refine ⟨z',hz',?_⟩
    rw [invRead_eq hW (hg T) (subset_closure hz'.2),anglePt, mul_neg,←sub_eq_add_neg]
    simpa [dist_comm] using hnear
  · intro n p hp heq
    have hv : p.2∈Ioo 0 ε := ⟨(by positivity : 0<1/((n:ℝ)+1)).trans_le hp.2.1,hp.2.2.trans_lt hdε⟩
    have he : radialTip W p.1=cis (W 0-e.sign*p.2) := by
      change tipCode W p.1=anglePt e W (-p.2) at heq
      rw [hcode,anglePt,mul_neg,←sub_eq_add_neg] at heq
      exact heq
    exact (hB p.2 hv).2 ⟨p.1,hp.1,he⟩
  · intro n p hp heq
    let δ : ℝ≥0 := 1/(n+1)
    have hd' : 0<δ := by dsimp [δ];positivity
    have hu : p.1.1∈Ioc 0 T := ⟨hd'.trans_le hp.1.1.1.1,hp.1.1.1.2⟩
    have hv : p.1.2∈Ioc 0 T := ⟨hd'.trans_le hp.1.1.2.1,hp.1.1.2.2⟩
    have huv : p.1.1<p.1.2 := (lt_add_of_pos_right _ hd').trans_le hp.2.1
    have hα : p.2.1∈Ioo 0 (2*π) := ⟨(NNReal.coe_pos.2 hd').trans_le hp.1.2.1.1,by linarith [hp.1.2.1.2,NNReal.coe_pos.2 hd']⟩
    have hβ : p.2.2∈Ioo 0 (2*π) := ⟨(NNReal.coe_pos.2 hd').trans_le hp.1.2.2.1,by linarith [hp.1.2.2.2,NNReal.coe_pos.2 hd']⟩
    have hEq1 : radialTip W p.1.1=anglePt e W p.2.1 := by simpa [hcode] using heq.1
    have hEq2 : radialTip W p.1.2=anglePt e W p.2.2 := by simpa [hcode] using heq.2
    have hhit1 : p.1.1∈hits W T := ⟨hu,hEq1.symm ▸ SectorSeparation.cis_mem_circle _⟩
    have hhit2 : p.1.2∈hits W T := ⟨hv,hEq2.symm ▸ SectorSeparation.cis_mem_circle _⟩
    obtain ⟨h1,hc1⟩ := hC _ hhit1
    obtain ⟨h2,hc2⟩ := hC _ hhit2
    have hcα : c p.1.1=p.2.1 := anglePt_injOn e W ⟨h1.1,by linarith [h1.2,hε.1]⟩ hα (hc1.symm.trans hEq1)
    have hcβ : c p.1.2=p.2.2 := anglePt_injOn e W ⟨h2.1,by linarith [h2.2,hε.1]⟩ hβ (hc2.symm.trans hEq2)
    have hlt := hcm hhit1 hhit2 huv
    rw [hcα,hcβ] at hlt
    exact hlt.not_ge hp.2.2

/-- Conversely the Borel tests on a generated path with no return to
its seed supply the exact open retained interval and strict ordering. -/
theorem outcome_of_bankCode {W : Angle} {T : ℝ≥0} {e : Side} (hW : Continuous W)
    (hg : ∀ t,diskGenerated W t) (hc : Continuous (radialTip W))
    (hno : ∀ t>0,radialTip W t≠cis (W 0)) (h : W∈BankCode e T) : BankOutcome W e T := by
  obtain ⟨ε,hε,hAccess,hAvoid,hOrder⟩ := h
  have hcode := tipCode_eq hW hc hg
  have hA (v : ℚ) (hv : (v:ℝ)∈Ioo (0:ℝ) (ε:ℝ)) : anglePt e W (-v:ℝ)∈closure (radialDomain W T) := by
    rw [←closure_dense_inv (hg T)]
    apply Metric.mem_closure_iff.2
    intro δ hδ
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨z,hz,hnear⟩ := hAccess v hv n
    rw [invRead_eq hW (hg T) (subset_closure hz.2)] at hnear
    exact ⟨_,⟨z,hz,rfl⟩,by rw [dist_comm];exact lt_trans hnear hn⟩
  have hAall : ∀ v∈Ioo (0:ℝ) (ε:ℝ),anglePt e W (-v)∈closure (radialDomain W T) := by
    have hcl : IsClosed ((fun v : ℝ=>anglePt e W (-v)) ⁻¹' closure (radialDomain W T)) :=
      isClosed_closure.preimage ((continuous_anglePt e W).comp continuous_neg)
    have hsub : Set.range ((↑) : ℚ→ℝ)∩Ioo (0:ℝ) (ε:ℝ) ⊆
        (fun v : ℝ=>anglePt e W (-v)) ⁻¹' closure (radialDomain W T) := by
      rintro _ ⟨⟨v,rfl⟩,hv⟩;exact hA v hv
    refine fun v hv=>closure_minimal hsub hcl ?_
    rw [inter_comm]
    exact Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo hv
  have hAvoidAll (v : ℝ) (hv : v∈Ioc (0:ℝ) (ε:ℝ)) : anglePt e W (-v)∉radialTip W '' Icc 0 T := by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hv.1
    rintro ⟨t,ht,he⟩
    exact hAvoid n (t,v) ⟨ht,⟨hn.le,hv.2⟩⟩ (by simpa [hcode] using he)
  have hAngle (u : ℝ≥0) (hu : u∈hits W T) : ∃ v∈Ioo (0:ℝ) (2*π-(ε:ℝ)),anglePt e W v=radialTip W u := by
    obtain ⟨v,hv,hve⟩ := anglePt_exists e W hu.2 (hno u hu.1.1)
    have hv' : v<2*π-(ε:ℝ) := by
      by_contra! hn
      have hδ : 2*π-v∈Ioc (0:ℝ) (ε:ℝ) := ⟨by linarith [hv.2],by linarith⟩
      have he : anglePt e W (-(2*π-v))=anglePt e W v := by
        cases e <;> simp only [anglePt,Side.sign,neg_mul,one_mul]
        · rw [show W 0+ -(-(2*π-v))=W 0-v+2*π by ring,show ∀ x : ℝ,cis (x+2*π)=cis x from fun x=>by simpa using cis_add_turns x 1]
          congr 1
        · rw [show W 0+ -(2*π-v)=W 0+v-2*π*(1:ℤ) by push_cast;ring,N21_1.cis_sub_int]
      exact hAvoidAll _ hδ ⟨u,⟨hu.1.1.le,hu.1.2⟩,hve.symm.trans he.symm⟩
    exact ⟨v,⟨hv.1,hv'⟩,hve⟩
  choose c hc using hAngle
  classical
  let C (u : ℝ≥0) : ℝ := if h : u∈hits W T then c u h else 0
  have hC (u : ℝ≥0) (hu : u∈hits W T) : C u∈Ioo (0:ℝ) (2*π-(ε:ℝ)) ∧ anglePt e W (C u)=radialTip W u := by
    simpa [C,hu] using hc u hu
  refine ⟨ε,hε,fun v hv=>⟨?_,?_⟩,C,?_,fun u hu=>⟨(hC u hu).1,(hC u hu).2.symm⟩⟩
  · simpa [anglePt,mul_neg,←sub_eq_add_neg] using hAall v hv
  · simpa [anglePt,mul_neg,←sub_eq_add_neg] using hAvoidAll v ⟨hv.1,hv.2.le⟩
  · intro u hu v hv huv
    by_contra! hrev
    have hα := (hC u hu).1
    have hβ := (hC v hv).1
    have hsep : (0:ℝ)<(v:ℝ)-(u:ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 huv)
    let m := min (u:ℝ) (min ((v:ℝ)-(u:ℝ)) (min (C u) (min (C v) (min (2*π-C u) (2*π-C v)))))
    have hm : 0 < m := by dsimp [m];exact lt_min (NNReal.coe_pos.2 hu.1.1) (lt_min hsep (lt_min hα.1 (lt_min hβ.1 (lt_min (by linarith [hα.2,hε.1]) (by linarith [hβ.2,hε.1])))))
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hm
    have hd (a : ℝ) (ha : m≤a) : 1/((n:ℝ)+1)≤a := hn.le.trans ha
    let d : ℝ≥0 := 1/(n+1)
    have hdR : (d:ℝ)=1/((n:ℝ)+1) := by simp [d]
    have hdu : d≤u := NNReal.coe_le_coe.1 (by rw [hdR];exact hd _ (min_le_left ..))
    have hdsep : u+d≤v := NNReal.coe_le_coe.1 (by rw [NNReal.coe_add,hdR];linarith [hd _ ((min_le_right ..).trans (min_le_left ..))])
    have hda : (d:ℝ)≤C u := by rw [hdR];exact hd _ ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
    have hdb : (d:ℝ)≤C v := by rw [hdR];exact hd _ ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    have hda' : C u≤2*π-(d:ℝ) := by rw [hdR];linarith [hd _ ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))))]
    have hdb' : C v≤2*π-(d:ℝ) := by rw [hdR];linarith [hd _ ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))))]
    have hp : ((u,v),(C u,C v))∈orderCompact T n :=
      ⟨⟨⟨⟨hdu,hu.1.2⟩,⟨hdu.trans huv.le,hv.1.2⟩⟩,⟨⟨hda,hda'⟩,⟨hdb,hdb'⟩⟩⟩,hdsep,hrev⟩
    exact hOrder n ((u,v),(C u,C v)) hp ⟨by simpa [hcode] using (hC u hu).2.symm,by simpa [hcode] using (hC v hv).2.symm⟩

end IGBlueprint.Lib.N28_1BankCodeEquiv
