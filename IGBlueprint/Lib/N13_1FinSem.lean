import IGBlueprint.Lib.N13_1FinArc
import IGBlueprint.Lib.N13_1FinSlit

/-!
# Node 13.1: charts in disk coordinates, without injectivity on the boundary

`Sem f`: `f` is conformal on the half-plane and continuous on its closure. `sem_form`: its form in disk
coordinates, normalized at a point `w`. `sem_lim`: if the disk forms converge uniformly on the closed disk and
the two ends have single preimages in the limit, then the charts converge continuously.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N17_2Chart (mem_half pole_mem pt_zero_mem aff aff_pt continuous_aff mapsTo_aff
  mapsTo_aff_half)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

/-- A chart that may glue boundary points. -/
structure Sem (f : SphereMap) : Prop where
  cont : ContinuousOn f (closure half)
  injh : InjOn f half
  up : MapsTo f half half
  diff : DifferentiableOn ℂ (localCoord f) H

namespace Sem

variable {f : SphereMap}

theorem maps (h : Sem f) : MapsTo f (closure half) (closure half) := by
  intro p hp
  exact closure_mono h.up.image_subset (h.cont.image_closure ⟨p, hp, rfl⟩)

theorem pt_eq (h : Sem f) {z : ℂ} (hz : z ∈ H) : f (pt z) = pt (localCoord f z) := by
  refine (N17_2Chart.pt_value fun e => ?_).symm
  have h1 := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [e] at h1
  obtain ⟨w, -, hw⟩ := h1
  exact OnePoint.coe_ne_infty w hw

theorem mapsH (h : Sem f) : MapsTo (localCoord f) H H := by
  intro z hz
  have h1 := h.up (show pt z ∈ half from ⟨z, hz, rfl⟩)
  rw [h.pt_eq hz] at h1
  exact mem_half.1 h1

theorem dil (h : Sem f) {a : ℝ} (ha : 0 < a) : Sem (f ∘ aff a 0) := by
  have e := N7_3Fin.Emb.aff ha 0
  refine ⟨h.cont.comp e.cont e.maps, h.injh.comp (e.inj.mono subset_closure) e.up, h.up.comp e.up, ?_⟩
  refine (h.diff.comp e.diff e.mapsH).congr fun z hz => ?_
  show value (f (aff a 0 (pt z))) = value (f (pt (localCoord (aff a 0) z)))
  rw [e.pt_eq hz]

end Sem

theorem _root_.IGBlueprint.Lib.N7_3Fin.Emb.sem {f : SphereMap} (h : N7_3Fin.Emb f) : Sem f :=
  ⟨h.cont, h.inj.mono subset_closure, h.up, h.diff⟩

theorem Slit.sem {a : Curve} {h : SphereMap} {r : Side → ℝ → ℝ} (hs : Slit a h r) : Sem h where
  cont := hs.chart.1.2
  injh := hs.chart.1.1.2.2.1.injOn
  up := fun _ hp => (hs.chart.1.1.2.2.1.mapsTo hp).1
  diff := fun z hz => (hs.chart.1.1.2.2.2.2 z (mem_half.2 hz) fun e => by
    obtain ⟨w, -, hw⟩ := (hs.chart.1.1.2.2.1.mapsTo (mem_half.2 hz)).1
    rw [e] at hw
    exact OnePoint.coe_ne_infty w hw).differentiableWithinAt

/-- A chart in disk coordinates, normalized at the point `w`. -/
structure SForm (f : SphereMap) (w ζ β : ℂ) (Φ : ℂ → ℂ) : Prop where
  im : 0 < ζ.im
  unit : ‖ζ‖ = 1
  rot : ‖β‖ = 1
  cont : ContinuousOn Φ (closedBall 0 1)
  diff : DifferentiableOn ℂ Φ (ball 0 1)
  inj : InjOn Φ (ball 0 1)
  zero : Φ 0 = 0
  pos : 0 < deriv Φ 0
  eq : ∀ q ∈ closure half, Φ (β * kap ζ q) = kap w (f q)

theorem sem_form {f : SphereMap} (hf : Sem f) {w : ℂ} (hw : 0 < w.im) (hm : pt w ∈ f '' half) :
    ∃ a : ℝ, 0 < a ∧ ∃ ζ β Φ, SForm (f ∘ aff a 0) w ζ β Φ := by
  obtain ⟨_, ⟨z, hz, rfl⟩, hzw⟩ := hm
  have hz' : 0 < z.im := hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz'
  have ha : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set g := f ∘ aff ‖z‖ 0 with hg
  have hge : Sem g := hf.dil ha
  set ζ : ℂ := (‖z‖ : ℂ)⁻¹ * z with hζd
  have hζ : 0 < ζ.im := by
    have : ζ = ((‖z‖⁻¹ : ℝ) : ℂ) * z := by rw [hζd]; push_cast; rfl
    rw [this, Complex.im_ofReal_mul]
    positivity
  have hu : ‖ζ‖ = 1 := by
    rw [hζd, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ha.ne']
  have hgζ : g (pt ζ) = pt w := by
    rw [hg, Function.comp_apply, aff_pt, ← hzw]
    congr 2
    rw [hζd]
    have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
    simp
  set Ψ : ℂ → ℂ := fun u => kap w (g (kin ζ u)) with hΨ
  have hΨc : ContinuousOn Ψ (closedBall 0 1) :=
    (kap_continuousOn hw).comp (hge.cont.comp (kin_continuousOn hζ) fun u hu => kin_shut hζ hu)
      fun u hu => hge.maps (kin_shut hζ hu)
  have hΨi : InjOn Ψ (ball 0 1) := fun u hu v hv h => by
    have hu' := ball_subset_closedBall hu
    have hv' := ball_subset_closedBall hv
    have h1 := hge.injh (kin_half hζ hu) (kin_half hζ hv)
      (kap_inj hw (hge.maps (kin_shut hζ hu')) (hge.maps (kin_shut hζ hv')) h)
    rw [← kap_kin (w := u) hζ, h1, kap_kin hζ]
  have hΨ0 : Ψ 0 = 0 := by
    have h1 : kin ζ 0 = pt ζ := by rw [kin, ite_eq_right zero_ne_one]; simp
    show kap w (g (kin ζ 0)) = 0
    rw [h1, hgζ, kap_pt, sub_self, zero_div]
  have hΨd : DifferentiableOn ℂ Ψ (ball 0 1) := by
    set r : ℂ → ℂ := fun u => (ζ - conj ζ * u) / (1 - u) with hr
    have hne : ∀ u ∈ ball (0 : ℂ) 1, (1 : ℂ) - u ≠ 0 := fun u hu h => by
      rw [mem_ball_zero_iff, ← sub_eq_zero.1 h] at hu
      simp at hu
    have hne' : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 1 := fun u hu h => hne u hu (by rw [h, sub_self])
    have hrd : DifferentiableOn ℂ r (ball 0 1) :=
      DifferentiableOn.div (by fun_prop) (by fun_prop) hne
    have hrm : MapsTo r (ball 0 1) H := fun u hu => by
      have := kin_half hζ hu
      rw [kin, ite_eq_right (hne' u hu)] at this
      exact mem_half.1 this
    have hm2 : DifferentiableOn ℂ (fun z : ℂ => (z - w) / (z - conj w)) H :=
      DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => den_ne hw (le_of_lt hz)
    refine (hm2.comp (hge.diff.comp hrd hrm) fun u hu => hge.mapsH (hrm hu)).congr fun u hu => ?_
    show kap w (g (kin ζ u)) = _
    rw [kin, ite_eq_right (hne' u hu)]
    show kap w (g (pt (r u))) = _
    rw [hge.pt_eq (hrm hu), kap_pt]
    rfl
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hder : deriv Ψ 0 ≠ 0 :=
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hΨd hΨi h0
  set d := deriv Ψ 0 with hd
  set β : ℂ := d / ‖d‖ with hβ
  have hdn : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hder)
  have hβu : ‖β‖ = 1 := by
    rw [hβ, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hder)]
  have hβc : conj β * β = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hβu]; simp
  have hrot : ∀ {r : Set ℂ}, (r = ball 0 1 ∨ r = closedBall 0 1) → MapsTo (fun u => conj β * u) r r := by
    rintro r (rfl | rfl) u hu
    · rw [mem_ball_zero_iff] at hu ⊢
      rwa [norm_mul, Complex.norm_conj, hβu, one_mul]
    · rw [mem_closedBall_zero_iff] at hu ⊢
      rwa [norm_mul, Complex.norm_conj, hβu, one_mul]
  refine ⟨‖z‖, ha, ζ, β, fun u => Ψ (conj β * u), hζ, hu, hβu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hΨc.comp (by fun_prop) (hrot (.inr rfl))
  · exact hΨd.comp (by fun_prop) (hrot (.inl rfl))
  · intro u hu v hv h
    have h1 := hΨi (hrot (.inl rfl) hu) (hrot (.inl rfl) hv) h
    have h2 : conj β ≠ 0 := left_ne_zero_of_mul_eq_one hβc
    exact mul_left_cancel₀ h2 h1
  · simpa using hΨ0
  · have h1 : HasDerivAt Ψ d (conj β * 0) := by
      rw [mul_zero]
      exact (hΨd.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ => conj β * u) (conj β) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (conj β)
    have h3 := (h1.comp (0 : ℂ) h2).deriv
    have h4 : d * conj β = ‖d‖ := by
      rw [hβ, map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
    change 0 < deriv (Ψ ∘ fun u => conj β * u) 0
    rw [h3, h4]
    exact_mod_cast norm_pos_iff.2 hder
  · intro q hq
    show kap w (g (kin ζ (conj β * (β * kap ζ q)))) = _
    rw [← mul_assoc, hβc, one_mul, kin_kap hζ hq]

namespace SForm

variable {f : SphereMap} {w ζ β : ℂ} {Θ : ℂ → ℂ}

theorem rot_inv (h : SForm f w ζ β Θ) : conj β * β = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.rot]; simp

theorem arg_mem (h : SForm f w ζ β Θ) {q : Sph} (hq : q ∈ closure half) :
    β * kap ζ q ∈ closedBall (0 : ℂ) 1 := by
  have := kap_shut h.im hq
  rw [mem_closedBall_zero_iff] at this ⊢
  rwa [norm_mul, h.rot, one_mul]

theorem arg_half (h : SForm f w ζ β Θ) {q : Sph} (hq : q ∈ closure half) :
    β * kap ζ q ∈ ball (0 : ℂ) 1 ↔ q ∈ half := by
  have e : β * kap ζ q ∈ ball (0 : ℂ) 1 ↔ kap ζ q ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, h.rot, one_mul]
  rw [e]
  refine ⟨fun h1 => ?_, kap_half h.im⟩
  rw [← kin_kap h.im hq]
  exact kin_half h.im h1

/-- Every point of the closed disk is the coordinate of a point. -/
theorem point (h : SForm f w ζ β Θ) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    ∃ q ∈ closure half, β * kap ζ q = u := by
  have h1 : conj β * u ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff] at hu ⊢
    rwa [norm_mul, Complex.norm_conj, h.rot, one_mul]
  refine ⟨kin ζ (conj β * u), kin_shut h.im h1, ?_⟩
  rw [kap_kin h.im, ← mul_assoc, mul_comm β, h.rot_inv, one_mul]

theorem im_ball (h : SForm f w ζ β Θ) : Θ '' ball 0 1 = kap w '' (f '' half) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h.point (ball_subset_closedBall hu)
    exact ⟨f q, ⟨q, (h.arg_half hq).1 hu, rfl⟩, (h.eq q hq).symm⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, (h.arg_half (subset_closure hq)).2 hq, h.eq q (subset_closure hq)⟩

end SForm

/-- **Convergence of charts from convergence of their disk forms.** -/
theorem sem_lim {f : ℕ → SphereMap} {h : SphereMap} (hf : ∀ n, Sem (f n)) (hh : Sem h)
    (hfp : ∀ n, f n pole = pole) (hhp : h pole = pole)
    (hf0 : Tendsto (fun n => f n (pt 0)) atTop (𝓝 (h (pt 0))))
    (hu1 : ∀ p ∈ closure half, h p = pole → p = pole)
    (hu0 : ∀ p ∈ closure half, h p = h (pt 0) → p = pt 0) {w : ℂ} (hw : 0 < w.im)
    {ζ β : ℕ → ℂ} {ζ' β' : ℂ} {Φ : ℕ → ℂ → ℂ} {Ψ : ℂ → ℂ} (hD : ∀ n, SForm (f n) w (ζ n) (β n) (Φ n))
    (hD' : SForm h w ζ' β' Ψ) (key : TendstoUniformlyOn Φ Ψ atTop (closedBall 0 1)) : N8_1Fin.CC f h := by
  -- points with a fixed value converge
  have hpt : ∀ {u : ℕ → ℂ} {v : ℂ}, (∀ n, u n ∈ closedBall (0 : ℂ) 1) → v ∈ closedBall (0 : ℂ) 1 →
      (∀ x ∈ closedBall (0 : ℂ) 1, Ψ x = Ψ v → x = v) →
      Tendsto (fun n => Φ n (u n)) atTop (𝓝 (Ψ v)) → Tendsto u atTop (𝓝 v) := by
    intro u v hu hv hun he
    have h1 : Tendsto (fun n => Ψ (u n)) atTop (𝓝 (Ψ v)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 key (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.1 he (ε / 2) (half_pos hε)] with n hn hn'
      linarith [dist_triangle (Ψ (u n)) (Φ n (u n)) (Ψ v), hn _ (hu n)]
    refine (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt (.of_forall hu) fun y hy hc => ?_
    refine hun y hy ?_
    have h2 : MapClusterPt (Ψ y) atTop (Ψ ∘ u) := by
      refine MapClusterPt.tendsto_comp' ?_ hc
      refine (hD'.cont y hy).tendsto.mono_left (inf_le_inf_left _ ?_)
      exact tendsto_principal.2 (.of_forall hu)
    exact eq_of_nhds_neBot (ClusterPt.mono h2 h1)
  have hun : ∀ q₀ ∈ closure half, (∀ p ∈ closure half, h p = h q₀ → p = q₀) →
      ∀ x ∈ closedBall (0 : ℂ) 1, Ψ x = Ψ (β' * kap ζ' q₀) → x = β' * kap ζ' q₀ := by
    intro q₀ hq₀ hq x hx e
    obtain ⟨p, hp, rfl⟩ := hD'.point hx
    rw [hD'.eq p hp, hD'.eq q₀ hq₀] at e
    rw [hq p hp (kap_inj hw (hh.maps hp) (hh.maps hq₀) e)]
  have b1 : Tendsto β atTop (𝓝 β') := by
    have := hpt (u := fun n => β n * kap (ζ n) pole) (v := β' * kap ζ' pole)
      (fun n => (hD n).arg_mem pole_mem) (hD'.arg_mem pole_mem)
      (hun pole pole_mem fun p hp e => hu1 p hp (e.trans hhp)) (by
        rw [hD'.eq _ pole_mem, hhp]
        refine tendsto_const_nhds.congr fun n => ?_
        rw [(hD n).eq _ pole_mem, hfp n])
    simpa using this
  have b2 : Tendsto (fun n => β n * ζ n ^ 2) atTop (𝓝 (β' * ζ' ^ 2)) := by
    have := hpt (u := fun n => β n * kap (ζ n) (pt 0)) (v := β' * kap ζ' (pt 0))
      (fun n => (hD n).arg_mem pt_zero_mem) (hD'.arg_mem pt_zero_mem) (hun (pt 0) pt_zero_mem hu0) (by
        rw [hD'.eq _ pt_zero_mem]
        have h1 := ((kap_continuousOn hw) _ (hh.maps pt_zero_mem)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hf0, .of_forall fun n => (hf n).maps pt_zero_mem⟩)
        refine h1.congr fun n => ?_
        rw [(hD n).eq _ pt_zero_mem]
        rfl)
    rw [kap_zero hD'.im hD'.unit] at this
    exact this.congr fun n => by rw [kap_zero (hD n).im (hD n).unit]
  have b3 : Tendsto (fun n => ζ n ^ 2) atTop (𝓝 (ζ' ^ 2)) := by
    have := ((Complex.continuous_conj.tendsto _).comp b1).mul b2
    simp only [Function.comp_apply] at this
    rw [← mul_assoc, hD'.rot_inv, one_mul] at this
    exact this.congr fun n => by rw [← mul_assoc, (hD n).rot_inv, one_mul]
  have b4 : Tendsto ζ atTop (𝓝 ζ') := by
    have hne : (‖1 - ζ' ^ 2‖ : ℂ) ≠ 0 := by
      have h1 : ζ' ^ 2 ≠ 1 := by
        rw [← kap_zero hD'.im hD'.unit]
        exact kap_ne_one hD'.im le_rfl
      exact_mod_cast norm_ne_zero_iff.2 (sub_ne_zero.2 h1.symm)
    have h1 : ContinuousAt (fun x : ℂ => Complex.I * (1 - x) / (‖1 - x‖ : ℂ)) (ζ' ^ 2) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hne
    have h2 := h1.tendsto.comp b3
    rw [← unit_eq hD'.im hD'.unit] at h2
    exact h2.congr fun n => (unit_eq (hD n).im (hD n).unit).symm
  intro q hq
  have c0 : ∀ᶠ y : ℕ × Sph in atTop ×ˢ 𝓝[closure half] q, y.2 ∈ closure half :=
    tendsto_snd.eventually self_mem_nhdsWithin
  have c1 : Tendsto (fun y : ℕ × Sph => β y.1 * kap (ζ y.1) y.2) (atTop ×ˢ 𝓝[closure half] q)
      (𝓝 (β' * kap ζ' q)) :=
    (b1.comp tendsto_fst).mul ((kap_cont hD'.im hq).comp (f := fun y : ℕ × Sph => (ζ y.1, y.2))
      ((b4.comp tendsto_fst).prodMk tendsto_snd))
  have c2 : Tendsto (fun y : ℕ × Sph => Ψ (β y.1 * kap (ζ y.1) y.2)) (atTop ×ˢ 𝓝[closure half] q)
      (𝓝 (kap w (h q))) := by
    rw [← hD'.eq q hq]
    exact (hD'.cont _ (hD'.arg_mem hq)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨c1, c0.mono fun y hy => (hD y.1).arg_mem hy⟩)
  have c3 : Tendsto (fun y : ℕ × Sph => kap w (f y.1 y.2)) (atTop ×ˢ 𝓝[closure half] q)
      (𝓝 (kap w (h q))) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [c0, Metric.tendsto_nhds.1 c2 (ε / 2) (half_pos hε),
      tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.1 key (ε / 2) (half_pos hε))]
      with y h1 h2 h3
    have h4 := h3 _ ((hD y.1).arg_mem h1)
    rw [(hD y.1).eq _ h1] at h4
    rw [dist_comm] at h4
    linarith [dist_triangle (kap w (f y.1 y.2)) (Ψ (β y.1 * kap (ζ y.1) y.2)) (kap w (h q))]
  have c4 := (kin_continuousOn hw _ (kap_shut hw (hh.maps hq))).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c3, c0.mono fun y hy => kap_shut hw ((hf y.1).maps hy)⟩)
  rw [kin_kap hw (hh.maps hq)] at c4
  refine c4.congr' (c0.mono fun y hy => ?_)
  exact kin_kap hw ((hf y.1).maps hy)

end IGBlueprint.Lib.N13_1Fin
