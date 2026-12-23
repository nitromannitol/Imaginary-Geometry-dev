import IGBlueprint.Lib.N72_3FinCfgClk
import IGBlueprint.Lib.N72_3FinRooExa
import IGBlueprint.Lib.N72_3FinRooTrn

/-!
# Node 72.3, `CfgStep`: the data of a collision from the lifted ray

`exists_cg`: a collision of the lifted ray gives `Cg` in logarithmic coordinates. `path_eq`: the later path over the disk is the path of the rest.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp radialCoverTip_zero)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N45_1Fin (drv)
open IGBlueprint.Lib.N56_4Fin (Dr)
open IGBlueprint.Lib.N47_2Fin (pathF path_def)

/-- The later path in logarithmic coordinates. -/
def Yl (r : Radial) (s t : ℝ) : ℂ := cv r (t - s).toNNReal * (fullTurn * Complex.I)

theorem bk_re (z : ℂ) : (z * (fullTurn * Complex.I)).re = -(fullTurn * z.im) := by simp; ring
theorem sc_deck (n : ℤ) (z : ℂ) : sc (deck n z) = sc z + n := by
  unfold sc deck
  rw [div_add' _ _ _ ci_ne]
  congr 1; push_cast; ring
theorem sc_Hc {z : ℂ} (h : z.re ≤ 0) : sc z ∈ Hc := by
  show 0 ≤ (sc z).im
  rw [sc_im]; exact div_nonneg (by linarith) ft_pos.le
theorem yl_sc (r : Radial) (s t : ℝ) : sc (Yl r s t) = cv r (t - s).toNNReal := sc_back _
theorem yl_ax {r : Radial} {s t x : ℝ} (h : cv r (t - s).toNNReal = x) : Yl r s t = ax x := by
  apply sc_inj; rw [yl_sc, sc_ax, h]

theorem cv_turn {r : Radial} (hA : AllGen r.W) {t : ℝ≥0} {n : ℤ} (h : cv r t = n) : r.tip t = cis (r.W 0) := by
  have h1 : radialCoverTip r.W t = r.W 0 + fullTurn * n := by
    unfold cv at h
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 ft_pos.ne')] at h
    linear_combination h
  show radialTip r.W t = _
  rw [← radialCoverTip_exp hA.cont (hA.gen0 t), h1]
  unfold cis fullTurn
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

theorem exists_cg {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {w v : ℝ → ℝ} {s : ℝ} {r : Radial} (hS : Sf e a b T d) (R : Dr d w)
    (hs : d.separator w v) (hg : w s - v s = fullTurn) (hr : ∃ n : ℤ, r.W = fun t => drv w s t + fullTurn * n) (hN : Nr r) :
    Cg e a b T d s (Ec d w s ∘ sc) (Yl r s) := by
  obtain ⟨n, hr⟩ := hr
  obtain ⟨⟨-, hv, -⟩, -, hc⟩ := hs
  have hc' : d.boundedCase w ∧ ∀ s x, d.test s (w s) x → v s = x := by
    refine hc.resolve_left fun h1 => ?_
    have := (h1.2 s).2.2
    exact absurd hg this.ne
  obtain ⟨⟨hb, hd⟩, hu⟩ := hc'
  have hT : Dense {s | d.test s (w s) (v s)} := by
    refine hd.mono fun t ht => ?_
    obtain ⟨x, hx⟩ := ht
    show d.test t (w t) (v t); rw [hu t x hx]; exact hx
  have hv' : Continuous v := continuousOn_univ.1 hv
  have X := exists_ex R hb s hr hN.lim
  have hft := ft_pos
  have hsc : Continuous sc := sch.continuous
  have hEH : (Ec d w s ∘ sc) '' Hl = Ec d w s '' H := by
    rw [image_comp]; congr 1
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; exact sc_H.2 hx
    · intro hz; exact ⟨z * (fullTurn * Complex.I), sc_H.1 (by rw [sc_back]; exact hz), sc_back z⟩
  have hre := N56_1Fin.re_ends R.val
  have hco : Continuous fun t : ℝ => (t - s).toNNReal := by fun_prop
  refine ⟨hS, R.val.2.2.2.1, hre.1, hre.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact X.cE.comp hsc.continuousOn fun z hz => sc_Hc hz
  · refine X.hol.comp (Differentiable.differentiableOn ?_) fun z hz => sc_H.2 hz
    unfold sc; fun_prop
  · exact fun z hz z' hz' e1 => sc_inj (X.inj _ (sc_H.2 hz) _ (sc_Hc hz') e1)
  · intro z n; show Ec d w s (sc (deck n z)) = _; rw [sc_deck, X.per]; rfl
  · exact (X.cy.comp hco).mul continuous_const
  · unfold Yl; rw [sub_self, Real.toNNReal_zero, X.y0, zero_mul]
  · intro t; unfold Yl; rw [bk_re]; exact neg_nonpos.2 (mul_nonneg hft.le (X.yH _))
  · intro t ht
    show Ec d w s (sc (Yl r s t)) = _
    rw [yl_sc, X.tim, Real.coe_toNNReal _ (sub_nonneg.2 ht), add_sub_cancel]
  · exact fun z hz j t ht => X.out _ (sc_H.2 hz) j t ht
  · intro G h1 h2 h3; rw [hEH] at h3 ⊢; exact X.max G h1 h2 h3
  · intro φ ε u hε h1 h2 h3
    rw [hEH] at h2
    obtain ⟨x, hx, e1, g, h4, h5⟩ := X.acc φ ε u hε h1 h2 h3
    refine ⟨x * (fullTurn * Complex.I), ?_, ?_, fun z => g z * (fullTurn * Complex.I), fun z hz => ⟨?_, ?_⟩, h5.mul_const _⟩
    · rw [bk_re]; exact neg_nonpos.2 (mul_nonneg hft.le hx)
    · show Ec d w s (sc _) = u; rw [sc_back, e1]
    · exact sc_H.1 (by rw [sc_back]; exact (h4 z hz).1)
    · show Ec d w s (sc _) = _; rw [sc_back, (h4 z hz).2]
  · have h1 : Tendsto (fun t : ℝ => (t - s).toNNReal) atTop atTop := tendsto_real_toNNReal_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have h2 := (X.top.comp h1).const_mul_atTop hft
    refine (tendsto_neg_atTop_atBot.comp h2).congr fun t => ?_
    unfold Yl; rw [bk_re]; rfl
  · intro M
    obtain ⟨R', hR⟩ := X.high (-M / fullTurn)
    refine ⟨R', fun z h1 h2 => ?_⟩
    have := hR (sc z) (sc_Hc h1) h2
    rw [sc_im, div_lt_div_iff_of_pos_right hft] at this
    linarith
  · intro x j hx
    show ∃ t ≤ s, Ec d w s (sc (ax x)) = _
    rw [sc_ax]; exact ec_rim R hb s hv' hT hg x j hx
  · intro t ht m e1
    have h1 : cv r (t - s).toNNReal = m := by rw [← yl_sc, e1, sc_ax]; simp
    exact hN.ret _ (Real.toNNReal_pos.2 (sub_pos.2 ht)) (cv_turn hN.gen h1)
  · intro ε hε
    obtain ⟨t, h1, h2, h3, h4⟩ := hN.neg ε.toNNReal (Real.toNNReal_pos.2 hε)
    refine ⟨s + t, ⟨by simpa using h1, by have := (Real.lt_toNNReal_iff_coe_lt.1 h2); linarith⟩, _, h4, yl_ax ?_⟩
    rw [add_sub_cancel_left, Real.toNNReal_coe]
    exact Complex.ext (by simp) (by simpa using h3)
  · intro ε hε h1
    refine hN.pos ε.toNNReal (Real.toNNReal_pos.2 hε) (h1.mono ?_)
    rintro x ⟨hx, t, h2, h3, h4⟩
    refine ⟨hx, s + t, ⟨by simpa using h2, by have := (Real.lt_toNNReal_iff_coe_lt.1 h3); linarith⟩, yl_ax ?_⟩
    rw [add_sub_cancel_left, Real.toNNReal_coe, h4]

/-- **The later path over the disk.** -/
theorem path_eq {r : Radial} {s : ℝ} (hA : AllGen r.W) (hl : Tendsto r.tip atTop (𝓝 0)) (hc : Continuous (Yl r s)) (ht : Tendsto (fun t => (Yl r s t).re) atTop atBot) :
    (Curve.ofFun (yf s (Yl r s))).map (fun z => pt (cis (r.W 0) * value (ConeCollision.raw z))) = r.path := by
  have h1 : ∀ u ∈ Icc (0:ℝ) 1, pt (cis (r.W 0) * value (ConeCollision.raw (yf s (Yl r s) u))) = pathF r u := fun u hu => by
    unfold yf pathF
    by_cases h2 : u < 1
    · rw [if_pos h2, ite_eq_left h2, raw_sc]
      congr 1
      show cis (r.W 0) * Complex.exp _ = radialTip r.W _
      rw [← radialCoverTip_exp hA.cont (hA.gen0 _)]
      unfold Yl cv cis
      rw [← Complex.exp_add, add_sub_cancel_left]
      congr 1
      have := Complex.ofReal_ne_zero.2 ft_pos.ne'
      field_simp; ring
    · rw [if_neg h2, ite_eq_right h2, raw_pole]
      show pt (_ * 0) = _; rw [mul_zero]
  have h2 : ContinuousOn (pathF r) (Icc 0 1) := (whole_of (r := ⟨r.W, r.V, ⊤⟩) hA hl rfl).cont_path.congr fun x _ => rfl
  have h3 : ContinuousOn (fun u => pt (cis (r.W 0) * value (ConeCollision.raw (yf s (Yl r s) u)))) (Icc 0 1) := h2.congr h1
  rw [N62_7Fin.map_ofFun (P := fun z => pt (cis (r.W 0) * value (ConeCollision.raw z))) (yf_cont hc ht) h3, path_def]
  exact N1_2.ofFun_congr fun x hx => h1 x hx

end IGBlueprint.Lib.N72_3Fin.Cfg
