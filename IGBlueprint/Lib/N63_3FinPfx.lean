import IGBlueprint.Lib.N63_3FinASwi

/-!
# Node 63.3: a proper beginning of the path of a ray

`pfx_run`: a proper beginning of the path of a ray follows the ray, by one increasing change of time. `inc_of`, `out_of`: from one change of time to the
agreement on both sides of an inner time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N28_4Fin (Ridge pathX pathX_sig crv)
open IGBlueprint.Lib.N24_5Ray (sig sig_strictMono)
open IGBlueprint.Lib.N63_1Fin (Mvs clk_inv mvs_ray sig_log)

local notation "I" => unitInterval

variable {y : ℝ → ℂ} {z : ℂ}

/-- The path of a ray does not rest, also in its own clock. -/
theorem mvs_run (hR : Ridge y z) : Mvs (crv y z).run := by
  obtain ⟨φ, k⟩ := clocked_fun (q := pathX y z) hR.cont_path.continuousOn
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := clk_inv k (mvs_ray hR)
  intro r hr r' hr' hrr
  obtain ⟨x, hx, hne⟩ := mvs_ray hR _ (p3 hr) _ (p3 hr') (p2 hr hr' hrr)
  have hxI : x ∈ I := ⟨(p3 hr).1.trans hx.1, hx.2.trans (p3 hr').2⟩
  refine ⟨φ x, ⟨?_, ?_⟩, fun h' => hne ((k.run x hxI).symm.trans (h'.trans (p4 r hr)))⟩
  · rw [← p5 r hr]; exact k.mono (p3 hr) hxI hx.1
  · rw [← p5 r' hr']; exact k.mono hxI (p3 hr') hx.2

/-- **A proper beginning of the path of a ray follows the ray.** -/
theorem pfx_run (hR : Ridge y z) {B : Curve} (hB : B.StrictPrefix (crv y z)) (hne : B.start ≠ B.finish) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ (Ioc 0 1) ∧ StrictMonoOn σ (Ioc 0 1) ∧ ∀ r ∈ Ioc (0 : ℝ) 1, B.run r = pt (y (σ r)) := by
  obtain ⟨⟨t, ht, rfl⟩, hs⟩ := hB
  have z0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have z1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨φ₂, k2⟩ := N49_4Fin.part_clock (crv y z) 0 t
  have t1 : t < 1 := lt_of_le_of_ne ht.2 fun e => hs (by rw [e]; exact StrongMarkov.part_zero_one' _)
  have t0 : 0 < t := lt_of_le_of_ne ht.1 fun e => hne (by
    subst e
    have h5 : ∀ r ∈ I, ((crv y z).part 0 0).run r = (crv y z).run 0 := fun r hr => by
      obtain ⟨x, hx, rfl⟩ := k2.surj hr
      rw [k2.run x hx]; simp
    exact (h5 0 z0).trans (h5 1 z1).symm)
  obtain ⟨φ, k⟩ := clocked_fun (q := pathX y z) hR.cont_path.continuousOn
  obtain ⟨ψ, p1, p2, p3, p4, -⟩ := clk_inv k (mvs_ray hR)
  have hpm : Mvs fun s => (crv y z).run (0 + (t - 0) * s) := by
    intro r hr r' hr' hrr
    have hm : ∀ x ∈ I, 0 + (t - 0) * x ∈ I := fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.1, hx.2]⟩
    obtain ⟨x, hx, hne⟩ := mvs_run hR _ (hm r hr) _ (hm r' hr') (by nlinarith)
    refine ⟨x / t, ⟨(le_div_iff₀ t0).2 (by linarith [hx.1]), (div_le_iff₀ t0).2 (by linarith [hx.2])⟩, ?_⟩
    have e : 0 + (t - 0) * (x / t) = x := by rw [sub_zero, zero_add, mul_div_cancel₀ _ t0.ne']
    show (crv y z).run (0 + (t - 0) * (x / t)) ≠ _
    rw [e]; exact hne
  obtain ⟨ψ₂, r1, r2, r3, r4, -⟩ := clk_inv k2 hpm
  have hm : ∀ r ∈ I, 0 + (t - 0) * ψ₂ r ∈ I := fun r hr => ⟨by nlinarith [(r3 hr).1], by nlinarith [(r3 hr).1, (r3 hr).2]⟩
  set w : ℝ → ℝ := fun r => ψ (0 + (t - 0) * ψ₂ r) with hw
  have w1 : ContinuousOn w I := p1.comp (continuousOn_const.add (continuousOn_const.mul r1)) hm
  have w2 : StrictMonoOn w I := fun x hx x' hx' hxx => p2 (hm x hx) (hm x' hx') (by have := r2 hx hx' hxx; nlinarith)
  have w3 : ∀ r ∈ Ioc (0:ℝ) 1, w r ∈ Ioo (0:ℝ) 1 := fun r hr => by
    have hr' : r ∈ I := ⟨hr.1.le, hr.2⟩
    refine ⟨(p3 (hm 0 z0)).1.trans_lt (w2 z0 hr' hr.1), (p2 (hm r hr') z1 ?_).trans_le (p3 z1).2⟩
    nlinarith [(r3 hr').1, (r3 hr').2]
  have w4 : ∀ r ∈ I, ((crv y z).part 0 t).run r = pathX y z (w r) := fun r hr => (r4 r hr).trans (p4 _ (hm r hr))
  have hsub : Ioc (0:ℝ) 1 ⊆ I := fun x hx => ⟨hx.1.le, hx.2⟩
  refine ⟨fun r => Real.log (w r / (1 - w r)), ?_, ?_, fun r hr => ?_⟩
  · refine ContinuousOn.log ((w1.mono hsub).div (continuousOn_const.sub (w1.mono hsub)) fun r hr => ?_) fun r hr => ?_
    · have := (w3 r hr).2; linarith
    · have := w3 r hr; exact (div_pos this.1 (by linarith [this.2])).ne'
  · intro r hr r' hr' hrr
    refine sig_strictMono.lt_iff_lt.1 ?_
    show sig (Real.log _) < sig (Real.log _)
    have a1 := w3 r hr
    have a2 := w3 r' hr'
    rw [sig_log a1.1 a1.2, sig_log a2.1 a2.2]
    exact w2 (hsub hr) (hsub hr') hrr
  · have a1 := w3 r hr
    rw [w4 r (hsub hr)]
    show _ = pt (y (Real.log _))
    rw [← pathX_sig (z := z), sig_log a1.1 a1.2]

variable {f : ℝ → Sph} {σ : ℝ → ℝ} {S : Set ℝ} {a b T : ℝ}

/-- One change of time gives the agreement before and after an inner time. -/
theorem inc_out (hc : ContinuousOn σ S) (hm : StrictMonoOn σ S) (h : ∀ r ∈ S, f r = pt (y (σ r))) (hS : Icc a b ⊆ S) (ha : a < T) (hb : T < b) :
    Inc f (fun t => pt (y t)) T (σ T) ∧ Out f (fun t => pt (y t)) T (σ T) := by
  have h1 : Icc a T ⊆ S := (Icc_subset_Icc_right hb.le).trans hS
  have h2 : Icc T b ⊆ S := (Icc_subset_Icc_left ha.le).trans hS
  exact ⟨⟨a, ha, σ a, σ, hc.mono h1, hm.mono h1, rfl, rfl, fun r hr => h r (h1 hr)⟩, ⟨b, hb, σ b, σ, hc.mono h2, hm.mono h2, rfl, rfl, fun r hr => h r (h2 hr)⟩⟩

end IGBlueprint.Lib.N63_3Fin
