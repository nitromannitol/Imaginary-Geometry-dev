import IGBlueprint.Lib.N77_4Chain
import IGBlueprint.Lib.N27_3_Flat
import IGBlueprint.Lib.N27_5ExitIdent
import IGBlueprint.Lib.N35_3ChartFree

/-!
77.4: the disk angle along the outer edge of the strip, and `good_chain` in terms of the disk
coordinate. The disk coordinate is holomorphic, never zero, `2πi`-periodic and has a unimodular limit at
every point of the edge, so its logarithm has a limit there and the angle read is periodic mod `2π`.
Hence the two receiving sets stay apart mod `2π`.
-/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N77_4Chain
open IGBlueprint

def oStrip (m : ℝ) : Set ℂ := {w | w.re ∈ Ioo 0 m}

/-- The logarithm of the disk coordinate, 0 at the outer edge at height 0. -/
noncomputable def lift (m : ℝ) (F : ℂ → ℂ) : ℂ → ℂ :=
  Classical.epsilon fun ζ => DifferentiableOn ℂ ζ (oStrip m) ∧
    (∀ w ∈ oStrip m, Complex.exp (ζ w) = F w) ∧ Tendsto ζ (𝓝[oStrip m] (m : ℂ)) (𝓝 0)

noncomputable def angle (m : ℝ) (F : ℂ → ℂ) (y : ℝ) : ℝ :=
  (limUnder (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (lift m F)).im

theorem isOpen_oStrip (m : ℝ) : IsOpen (oStrip m) := isOpen_Ioo.preimage Complex.continuous_re

theorem convex_oStrip (m : ℝ) : Convex ℝ (oStrip m) :=
  (convex_Ioo (0:ℝ) m).linear_preimage Complex.reLm

theorem edge_mem_closure {m : ℝ} (hm : 0 < m) (y : ℝ) : (m : ℂ) + y * Complex.I ∈ closure (oStrip m) := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have h1 : 0 < min (ε/2) (m/2) := lt_min (half_pos hε) (half_pos hm)
  refine ⟨((m - min (ε/2) (m/2) : ℝ) : ℂ) + y * Complex.I, ?_, ?_⟩
  · have h2 := min_le_right (ε/2) (m/2)
    have e : (((m - min (ε/2) (m/2) : ℝ) : ℂ) + y * Complex.I).re = m - min (ε/2) (m/2) := by
      rw [Complex.add_re, Complex.ofReal_re]; simp
    change _ ∈ Ioo 0 m
    rw [e]; exact ⟨by linarith, by linarith⟩
  · have e : (m : ℂ) + y * Complex.I - (((m - min (ε/2) (m/2) : ℝ) : ℂ) + y * Complex.I)
        = (min (ε/2) (m/2) : ℝ) := by push_cast; ring
    rw [Complex.dist_eq, e, Complex.norm_real, Real.norm_of_nonneg h1.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- A continuous logarithm has a limit wherever the function has a nonzero one. -/
theorem lim_log {m : ℝ} (hm : 0 < m) {F ζ : ℂ → ℂ} (hζ : ContinuousOn ζ (oStrip m))
    (he : ∀ w ∈ oStrip m, Complex.exp (ζ w) = F w) {y : ℝ} {c : ℂ} (hc : c ≠ 0)
    (hF : Tendsto F (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (𝓝 c)) :
    ∃ L : ℂ, Complex.exp L = c ∧ Tendsto ζ (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (𝓝 L) := by
  set p := (m : ℂ) + y * Complex.I with hp
  have hdiv : Tendsto (fun w => F w / c) (𝓝[oStrip m] p) (𝓝 1) := by
    have := hF.div_const c; rwa [div_self hc] at this
  have h1 : ∀ᶠ w in 𝓝[oStrip m] p, F w / c ∈ Metric.ball (1:ℂ) (1/2) :=
    hdiv (Metric.ball_mem_nhds _ (by norm_num))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set T := Metric.ball p r ∩ oStrip m with hT
  have hTne : T.Nonempty := by
    obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 (edge_mem_closure hm y) r hr
    exact ⟨w, by rw [Metric.mem_ball, dist_comm]; exact hd, hw⟩
  have hTc : Convex ℝ T := (convex_ball p r).inter (convex_oStrip m)
  have hslit : ∀ w ∈ T, F w / c ∈ Complex.slitPlane := by
    intro w hw
    have h2 : F w / c ∈ Metric.ball (1:ℂ) (1/2) := hsub hw
    rw [Metric.mem_ball, Complex.dist_eq] at h2
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have h3 := (abs_le.1 (Complex.abs_re_le_norm (F w / c - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h3
    linarith
  have hlog : ContinuousOn (fun w => Complex.log (F w / c)) T := by
    have h4 : ContinuousOn F T :=
      (Complex.continuous_exp.comp_continuousOn (hζ.mono inter_subset_right)).congr
        fun w hw => (he w hw.2).symm
    exact (h4.div_const c).clog hslit
  have : PreconnectedSpace T := Subtype.preconnectedSpace hTc.isPreconnected
  obtain ⟨w0, hw0⟩ := hTne
  set ξ : ℂ → ℂ := fun w => ζ w - Complex.log (F w / c) with hξ
  have hξc : ContinuousOn ξ T := (hζ.mono inter_subset_right).sub hlog
  have hexp : ∀ w ∈ T, Complex.exp (ξ w) = c := by
    intro w hw
    have h5 : F w / c ≠ 0 := Complex.slitPlane_ne_zero (hslit w hw)
    have h6 : F w ≠ 0 := by rw [← he w hw.2]; exact Complex.exp_ne_zero _
    rw [hξ]
    change Complex.exp (ζ w - Complex.log (F w / c)) = c
    rw [Complex.exp_sub, Complex.exp_log h5, he w hw.2]
    field_simp
  have hconst : ∀ w ∈ T, ξ w = ξ w0 := by
    intro w hw
    have := IGBlueprint.Lib.N27_3.sub_const_of_exp_eq (X := T) (A := fun x => ξ x)
      (B := fun _ => ξ w0) hξc.restrict continuous_const
      (fun x => (hexp x x.2).trans (hexp w0 hw0).symm) ⟨w0, hw0⟩ ⟨w, hw⟩
    simpa using this
  refine ⟨ξ w0, hexp w0 hw0, ?_⟩
  have h7 : Tendsto (fun w => ξ w0 + Complex.log (F w / c)) (𝓝[oStrip m] p) (𝓝 (ξ w0 + Complex.log 1)) :=
    tendsto_const_nhds.add (hdiv.clog Complex.one_mem_slitPlane)
  rw [Complex.log_one, add_zero] at h7
  refine h7.congr' ?_
  have h8 : ∀ᶠ w in 𝓝[oStrip m] p, w ∈ T :=
    Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hr)) self_mem_nhdsWithin
  filter_upwards [h8] with w hw
  rw [← hconst w hw, hξ]
  change ζ w - Complex.log (F w / c) + Complex.log (F w / c) = ζ w
  ring

theorem exists_lift {m : ℝ} (hm : 0 < m) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (oStrip m))
    (h0 : ∀ w ∈ oStrip m, F w ≠ 0) (h1 : Tendsto F (𝓝[oStrip m] (m : ℂ)) (𝓝 1)) :
    ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ (oStrip m) ∧ (∀ w ∈ oStrip m, Complex.exp (ζ w) = F w) ∧
      Tendsto ζ (𝓝[oStrip m] (m : ℂ)) (𝓝 0) := by
  have hne : (oStrip m).Nonempty := by
    have h2 : ((m/2 : ℝ) : ℂ).re = m/2 := Complex.ofReal_re _
    exact ⟨((m/2 : ℝ) : ℂ), by change _ ∈ Ioo 0 m; rw [h2]; exact ⟨by linarith, by linarith⟩⟩
  have : ContractibleSpace (oStrip m) := (convex_oStrip m).contractibleSpace hne
  have : LocallyPathConnectedSpace (oStrip m) := (isOpen_oStrip m).locallyPathConnectedSpace
  obtain ⟨Z, hZ⟩ := IGBlueprint.Lib.N27_3.exists_log_lift (X := oStrip m)
    ⟨(oStrip m).restrict F, hd.continuousOn.restrict⟩ (fun x => h0 x x.2)
  classical
  set z : ℂ → ℂ := fun w => if h : w ∈ oStrip m then Z ⟨w, h⟩ else 0 with hz
  have hzr : (oStrip m).domRestrict z = Z := by
    funext x
    change z x = Z x
    rw [hz]
    exact dif_pos x.2
  have hzc : ContinuousOn z (oStrip m) := by
    rw [continuousOn_iff_continuous_restrict, hzr]; exact Z.continuous
  have hze : ∀ w ∈ oStrip m, Complex.exp (z w) = F w := by
    intro w hw
    have h2 : z w = Z ⟨w, hw⟩ := dif_pos hw
    rw [h2]; exact hZ ⟨w, hw⟩
  have hzd : DifferentiableOn ℂ z (oStrip m) := by
    intro w hw
    have hFw := h0 w hw
    have hFd : DifferentiableAt ℂ F w := (hd w hw).differentiableAt ((isOpen_oStrip m).mem_nhds hw)
    have hg : DifferentiableAt ℂ (fun v => z w + Complex.log (F v / F w)) w := by
      refine (DifferentiableAt.clog (hFd.div_const _) ?_).const_add _
      rw [div_self hFw]; exact Complex.one_mem_slitPlane
    refine (hg.congr_of_eventuallyEq ?_).differentiableWithinAt
    have hzat : ContinuousAt z w := hzc.continuousAt ((isOpen_oStrip m).mem_nhds hw)
    have hn : ∀ᶠ v in 𝓝 w, z v - z w ∈ {u : ℂ | u.im ∈ Ioo (-π) π} := by
      have h3 : Tendsto (fun v => z v - z w) (𝓝 w) (𝓝 0) := by
        have := hzat.tendsto.sub_const (z w); rwa [sub_self] at this
      refine h3 ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds ?_)
      exact ⟨by rw [Complex.zero_im]; linarith [Real.pi_pos], by rw [Complex.zero_im]; exact Real.pi_pos⟩
    filter_upwards [hn, (isOpen_oStrip m).mem_nhds hw] with v hv hvs
    have h4 : F v / F w = Complex.exp (z v - z w) := by
      rw [Complex.exp_sub, hze v hvs, hze w hw]
    rw [h4, Complex.log_exp hv.1 hv.2.le]; ring
  have h1' : Tendsto F (𝓝[oStrip m] ((m : ℂ) + (0:ℝ) * Complex.I)) (𝓝 1) := by simpa using h1
  obtain ⟨L, hL, hlim⟩ := lim_log hm hzc hze one_ne_zero h1'
  have hlim' : Tendsto z (𝓝[oStrip m] (m : ℂ)) (𝓝 L) := by simpa using hlim
  refine ⟨fun w => z w - L, hzd.sub_const _, fun w hw => ?_, ?_⟩
  · rw [Complex.exp_sub, hL, div_one]; exact hze w hw
  · have := hlim'.sub_const L; rwa [sub_self] at this

/-- The angle read on the edge is periodic mod `2π`. -/
theorem angle_periodic {m : ℝ} (hm : 0 < m) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (oStrip m))
    (h0 : ∀ w ∈ oStrip m, F w ≠ 0) (hper : ∀ (w : ℂ) (k : ℤ), F (w + k * (2 * π * Complex.I)) = F w)
    (h1 : Tendsto F (𝓝[oStrip m] (m : ℂ)) (𝓝 1))
    (hE : ∀ y ∈ Ioo 0 fullTurn, ∃ a ∈ Ioo 0 fullTurn,
      Tendsto F (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (𝓝 (cis a)))
    (y : ℝ) (k : ℤ) : cis (angle m F (y + fullTurn * k)) = cis (angle m F y) := by
  have htp : 0 < fullTurn := by unfold fullTurn; positivity
  have hz := Classical.epsilon_spec (exists_lift hm hd h0 h1)
  change DifferentiableOn ℂ (lift m F) (oStrip m) ∧ (∀ w ∈ oStrip m, Complex.exp (lift m F w) = F w) ∧
    Tendsto (lift m F) (𝓝[oStrip m] (m : ℂ)) (𝓝 0) at hz
  have shift : ∀ (y : ℝ) (k : ℤ) (c : ℂ),
      Tendsto F (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (𝓝 c) →
      Tendsto F (𝓝[oStrip m] ((m : ℂ) + ((y + fullTurn * k : ℝ) : ℂ) * Complex.I)) (𝓝 c) := by
    intro y k c h
    set t : ℂ → ℂ := fun w => w + ((-k : ℤ) : ℂ) * (2 * π * Complex.I) with ht
    have h2 : Tendsto t (𝓝[oStrip m] ((m : ℂ) + ((y + fullTurn * k : ℝ) : ℂ) * Complex.I))
        (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) := by
      have h3 : t ((m : ℂ) + ((y + fullTurn * k : ℝ) : ℂ) * Complex.I) = (m : ℂ) + y * Complex.I := by
        rw [ht]; unfold fullTurn; push_cast; ring
      rw [← h3]
      refine ContinuousWithinAt.tendsto_nhdsWithin
        (continuous_id.add continuous_const).continuousWithinAt fun w hw => ?_
      have h4 : (t w).re = w.re := by rw [ht]; simp
      change (t w).re ∈ Ioo 0 m
      rw [h4]; exact hw
    refine (h.comp h2).congr fun w => ?_
    exact hper w (-k)
  have uni : ∀ y : ℝ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ k : ℤ,
      Tendsto F (𝓝[oStrip m] ((m : ℂ) + ((y + fullTurn * k : ℝ) : ℂ) * Complex.I)) (𝓝 c) := by
    intro y
    set n := toIcoDiv htp 0 y with hn
    set y0 := toIcoMod htp 0 y with hy0
    have hy : y = y0 + fullTurn * n := by
      have := toIcoMod_add_toIcoDiv_zsmul htp 0 y
      rw [← hn, ← hy0, zsmul_eq_mul] at this
      linarith [mul_comm (n:ℝ) fullTurn]
    have hmem : y0 ∈ Ico 0 fullTurn := by
      have := toIcoMod_mem_Ico htp 0 y
      rwa [zero_add] at this
    have : ∃ c : ℂ, ‖c‖ = 1 ∧ Tendsto F (𝓝[oStrip m] ((m : ℂ) + y0 * Complex.I)) (𝓝 c) := by
      rcases eq_or_lt_of_le hmem.1 with h | h
      · refine ⟨1, norm_one, ?_⟩
        rw [← h]; simpa using h1
      · obtain ⟨a, -, ha⟩ := hE y0 ⟨h, hmem.2⟩
        exact ⟨cis a, Complex.norm_exp_ofReal_mul_I a, ha⟩
    obtain ⟨c, hc, hlim⟩ := this
    refine ⟨c, hc, fun k => ?_⟩
    have := shift y0 (n + k) c hlim
    have e : y0 + fullTurn * ((n + k : ℤ) : ℝ) = y + fullTurn * k := by
      rw [hy]; push_cast; ring
    rwa [e] at this
  obtain ⟨c, hc, hlim⟩ := uni y
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have val : ∀ t : ℝ, Tendsto F (𝓝[oStrip m] ((m : ℂ) + t * Complex.I)) (𝓝 c) →
      cis (angle m F t) = c := by
    intro t ht
    obtain ⟨L, hL, hlt⟩ := lim_log hm hz.1.continuousOn hz.2.1 hc0 ht
    have : (𝓝[oStrip m] ((m : ℂ) + t * Complex.I)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (edge_mem_closure hm t)
    have h2 : angle m F t = L.im := congrArg Complex.im hlt.limUnder_eq
    have h3 : L.re = 0 := by
      have h4 := congrArg norm hL
      rw [Complex.norm_exp, hc] at h4
      exact (Real.exp_eq_one_iff _).1 h4
    have h5 : (L.im : ℂ) * Complex.I = L := by
      apply Complex.ext <;> simp [h3]
    rw [h2, cis, h5, hL]
  have a0 := hlim 0
  have e0 : y + fullTurn * ((0 : ℤ) : ℝ) = y := by simp
  rw [e0] at a0
  rw [val _ (hlim k), val _ a0]

/-- `good_chain` in terms of the disk coordinate `F` along the strip. -/
theorem good_chain_core (hP : Planar) (m a b : ℝ) (hm : 0 < m) (hab : b - a ∈ Ioo 0 fullTurn)
    (F : ℂ → ℂ) (hd : DifferentiableOn ℂ F (oStrip m)) (h0 : ∀ w ∈ oStrip m, F w ≠ 0)
    (hper : ∀ (w : ℂ) (k : ℤ), F (w + k * (2 * π * Complex.I)) = F w)
    (h1 : Tendsto F (𝓝[oStrip m] (m : ℂ)) (𝓝 1))
    (hE : ∀ y ∈ Ioo 0 fullTurn, ∃ a ∈ Ioo 0 fullTurn,
      Tendsto F (𝓝[oStrip m] ((m : ℂ) + y * Complex.I)) (𝓝 (cis a)))
    (off : Bool → ℤ) (rec : Bool → Set ℝ) (hdis : Disjoint (cis '' rec false) (cis '' rec true))
    (E : Bool → Set Sph)
    (hEdef : ∀ s, E s = {z | z ∈ oneEdge m ∧ angle m F (value z).im - fullTurn * off s ∈ rec s})
    (hr : ∀ s, IsPreconnected (E s))
    (A A' : Curve × Curve) (hA : Good m a b E A) (hA' : Good m a b E A') :
    ∃ (N : ℕ) (r s : ℕ → Curve), r 0 = A.2 ∧ r N = A'.2 ∧
      ∀ k < N, Good m a b E (s k, r k) ∧ Good m a b E (s k, r (k+1)) ∧
        (s k).finish = A.1.finish ∧ (r k).finish = A.2.finish := by
  refine chain hP m a b hm hab E (fun s => ?_) hr (fun y z hy hz k hk => ?_) A A' hA hA'
  · rw [hEdef]; exact fun z hz => hz.1
  rw [hEdef] at hy hz
  have val : ∀ t : ℝ, (value (pt ((m:ℂ) + (t:ℂ) * Complex.I))).im = t := by
    intro t; simp [value, pt]
  have h2 := hy.2
  have h3 := hz.2
  rw [val] at h2 h3
  have cisk : ∀ (t : ℝ) (n : ℤ), cis (t - fullTurn * n) = cis t := by
    intro t n
    unfold cis fullTurn
    have e : ((t - 2 * π * (n:ℝ) : ℝ) : ℂ) * Complex.I
        = (t:ℂ) * Complex.I - (n:ℂ) * (2 * π * Complex.I) := by push_cast; ring
    rw [e, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  have h4 : cis (angle m F y - fullTurn * off false) = cis (angle m F z - fullTurn * off true) := by
    rw [cisk, cisk, hk]
    exact angle_periodic hm hd h0 hper h1 hE z k
  exact disjoint_left.1 hdis ⟨_, h2, rfl⟩ (h4 ▸ ⟨_, h3, rfl⟩)

/-- The disk coordinate of a point of the strip, read through the two conformal maps. -/
theorem coord_props {m : ℝ} (G φ : SphereMap) (W V : Region)
    (hG : Extended G (pt '' {z : ℂ | Real.exp (-m) < ‖z‖ ∧ ‖z‖ < 1}) W) (hφ : Extended φ disc V)
    (hWV : W ⊆ V) (h00 : φ (pt 0) = pt 0) (h0W : pt 0 ∉ W) (hpole : pole ∉ V)
    (F : ℂ → ℂ) (hF : ∀ w, F w = localCoord (InverseOn φ disc) (value (G (pt (Complex.exp (w - m)))))) :
    DifferentiableOn ℂ F (oStrip m) ∧ (∀ w ∈ oStrip m, F w ≠ 0) ∧
      ∀ (w : ℂ) (k : ℤ), F (w + k * (2 * π * Complex.I)) = F w := by
  set f := localCoord φ with hf
  have hD : ∀ z ∈ IGBlueprint.D, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ IGBlueprint.D, φ (pt z) ≠ pole := fun z hz h => hpole (h ▸ hφ.1.2.2.1.mapsTo (hD z hz))
  have hpv : ∀ p : Sph, p ≠ pole → pt (value p) = p := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe z => rfl
  have hfd : DifferentiableOn ℂ f IGBlueprint.D := fun z hz =>
    (hφ.1.2.2.2.2 z (hD z hz) (hfin z hz)).differentiableWithinAt
  have hfi : InjOn f IGBlueprint.D := by
    intro z hz z' hz' h
    have h2 : φ (pt z) = φ (pt z') := by
      rw [← hpv _ (hfin z hz), ← hpv _ (hfin z' hz')]; exact congrArg pt h
    exact OnePoint.coe_injective (hφ.1.2.2.1.injOn (hD z hz) (hD z' hz') h2)
  have himg : f '' IGBlueprint.D = pt ⁻¹' V := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      change pt (value (φ (pt z))) ∈ V
      rw [hpv _ (hfin z hz)]
      exact hφ.1.2.2.1.mapsTo (hD z hz)
    · intro hv
      obtain ⟨p, ⟨z, hz, rfl⟩, h⟩ := hφ.1.2.2.1.surjOn hv
      refine ⟨z, hz, ?_⟩
      change value (φ (pt z)) = v
      rw [h]; rfl
  have hopen : IsOpen (pt ⁻¹' V) := hφ.1.2.1.1.preimage OnePoint.continuous_coe
  have hDo : IsOpen IGBlueprint.D := Metric.isOpen_ball
  have hinv : DifferentiableOn ℂ (Function.invFunOn f IGBlueprint.D) (pt ⁻¹' V) :=
    himg ▸ IGBlueprint.Lib.N27_5.exit_differentiableOn_inv hDo hfd hfi
  set g : ℂ → ℂ := fun w => value (G (pt (Complex.exp (w - m)))) with hg
  have ring : ∀ w ∈ oStrip m, Complex.exp (w - m) ∈ {z : ℂ | Real.exp (-m) < ‖z‖ ∧ ‖z‖ < 1} := by
    intro w hw
    have e : ‖Complex.exp (w - m)‖ = Real.exp (w.re - m) := by
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · rw [e, Real.exp_lt_exp]; linarith [hw.1]
    · rw [e, Real.exp_lt_one_iff]; linarith [hw.2]
  have hW : ∀ w ∈ oStrip m, G (pt (Complex.exp (w - m))) ∈ W := fun w hw =>
    hG.1.2.2.1.mapsTo ⟨_, ring w hw, rfl⟩
  have hGfin : ∀ w ∈ oStrip m, G (pt (Complex.exp (w - m))) ≠ pole := fun w hw h =>
    hpole (h ▸ hWV (hW w hw))
  have hgV : ∀ w ∈ oStrip m, g w ∈ pt ⁻¹' V := by
    intro w hw
    change pt (value _) ∈ V
    rw [hpv _ (hGfin w hw)]
    exact hWV (hW w hw)
  have hgd : DifferentiableOn ℂ g (oStrip m) := by
    intro w hw
    have h2 : DifferentiableAt ℂ (localCoord G) (Complex.exp (w - m)) :=
      hG.1.2.2.2.2 _ ⟨_, ring w hw, rfl⟩ (hGfin w hw)
    have h3 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w - m)) w :=
      (differentiableAt_id.sub_const _).cexp
    exact (h2.comp w h3).differentiableWithinAt
  have hval : ∀ w ∈ oStrip m, F w = Function.invFunOn f IGBlueprint.D (g w) ∧ Function.invFunOn f IGBlueprint.D (g w) ∈ IGBlueprint.D ∧
      f (Function.invFunOn f IGBlueprint.D (g w)) = g w := by
    intro w hw
    have h2 : g w ∈ f '' IGBlueprint.D := himg.symm ▸ hgV w hw
    have h3 : Function.invFunOn f IGBlueprint.D (g w) ∈ IGBlueprint.D := Function.invFunOn_mem h2
    have h4 : f (Function.invFunOn f IGBlueprint.D (g w)) = g w := Function.invFunOn_eq h2
    refine ⟨?_, h3, h4⟩
    have h5 : φ (pt (Function.invFunOn f IGBlueprint.D (g w))) = pt (g w) := by
      rw [← hpv _ (hfin _ h3)]; exact congrArg pt h4
    have h6 := IGBlueprint.Lib.N35_3.inverseOn_left hφ.1.2.2.1.injOn (hD _ h3)
    rw [h5] at h6
    rw [hF w]
    change value (InverseOn φ disc (pt (g w))) = _
    rw [h6]; rfl
  refine ⟨?_, fun w hw h => ?_, fun w k => ?_⟩
  · refine DifferentiableOn.congr ?_ fun w hw => (hval w hw).1
    exact hinv.comp hgd hgV
  · obtain ⟨e1, -, e3⟩ := hval w hw
    rw [e1] at h
    rw [h] at e3
    have h2 : f 0 = 0 := by
      change value (φ (pt 0)) = 0
      rw [h00]; rfl
    rw [h2] at e3
    refine h0W ?_
    have h3 : G (pt (Complex.exp (w - m))) = pt 0 := by
      rw [← hpv _ (hGfin w hw)]; exact congrArg pt e3.symm
    exact h3 ▸ hW w hw
  · have h2 : Complex.exp (w + k * (2 * π * Complex.I) - m) = Complex.exp (w - m) := by
      rw [add_sub_right_comm, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hF, hF, h2]

end IGBlueprint.Lib.N77_4Chain
