import IGBlueprint.Lib.N65_3FinCrs

/-!
# Node 65.3: a listed ray along the old bank

`oldRay`: at each interior visit of an old bank to the open half-plane a listed ray of the colour of the bank follows the bank before and after
the visit. The bank from an earlier time on is the end of the front of a comparison (`glue`), and the front rides on the rays (59.1, step 2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont part_map part_start part_finish part_tr part_all)
open IGBlueprint.Lib.N62_7Fin (exists_clocked Clocked)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 exists_seen)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)

local notation "I" => unitInterval

/-- **The clock of the end of a curve which is an image**, if the curve is constant on no interval. -/
theorem image_clock' {W F : Curve} {Φ : SphereMap} {t p : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hp : p ∈ Ico (0 : ℝ) 1)
    (hΦ : ContinuousOn Φ W.trace) (hF : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F.run c ≠ F.run a)
    (h : (W.part t 1).map Φ = F.part p 1) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc t 1) ∧ MonotoneOn f (Icc t 1) ∧ f t = p ∧ f 1 = 1 ∧ ∀ z ∈ Icc t 1, F.run (f z) = Φ (W.run z) := by
  have hd : 0 < 1 - t := by linarith [ht.2]
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have mt : ∀ s ∈ I, t + (1 - t) * s ∈ I := fun s hs => ⟨by nlinarith [hs.1, ht.1], by nlinarith [hs.2]⟩
  have hc1 : ContinuousOn (fun s => Φ (W.run (t + (1 - t) * s))) I :=
    ContinuousOn.comp (g := Φ) (t := W.trace) hΦ ((run_cont W).comp (by fun_prop)).continuousOn fun s hs => ⟨_, mt s hs, rfl⟩
  obtain ⟨κ, hκ⟩ := exists_clocked hc1
  obtain ⟨ν, hν⟩ := exists_clocked (F := fun s => F.run (p + (1 - p) * s)) ((run_cont F).comp (by fun_prop)).continuousOn
  have mp : ∀ s ∈ I, p + (1 - p) * s ∈ I := fun s hs => ⟨by nlinarith [hs.1, hp.1], by nlinarith [hs.2]⟩
  have hν' : StrictMonoOn ν I := hν.strict fun a b ha hab hb => by
    obtain ⟨c, hc, hn⟩ := hF (p + (1 - p) * a) (p + (1 - p) * b) (mp a ⟨ha, hab.le.trans hb⟩).1 (by nlinarith) (mp b ⟨ha.trans hab.le, hb⟩).2
    refine ⟨(c - p) / (1 - p), ⟨(le_div_iff₀ hp1).2 (by linarith [hc.1]), (div_le_iff₀ hp1).2 (by linarith [hc.2])⟩, ?_⟩
    show F.run (p + (1 - p) * ((c - p) / (1 - p))) ≠ _
    rw [mul_div_cancel₀ _ hp1.ne', add_sub_cancel]; exact hn
  have hSe : (Curve.ofFun fun s => Φ (W.run (t + (1 - t) * s))) = Curve.ofFun fun s => F.run (p + (1 - p) * s) :=
    (part_map ht.1 ht.2.le le_rfl hΦ).symm.trans h
  have hex : ∀ x ∈ I, ∃ y ∈ I, ν y = κ x := fun x hx => hν.surj (hκ.maps hx)
  choose! ρ ρm ρe using hex
  have hrun : ∀ x ∈ I, F.run (p + (1 - p) * ρ x) = Φ (W.run (t + (1 - t) * x)) := fun x hx => by
    rw [← hν.run _ (ρm x hx), ρe x hx, ← hSe]; exact hκ.run x hx
  have ρmono : MonotoneOn ρ I := fun x hx y hy hxy => (hν'.le_iff_le (ρm x hx) (ρm y hy)).1 (by
    rw [ρe x hx, ρe y hy]; exact hκ.mono hx hy hxy)
  have ρ0 : ρ 0 = 0 := hν'.injOn (ρm 0 mem0) mem0 (by rw [ρe 0 mem0, hκ.zero, hν.zero])
  have ρ1 : ρ 1 = 1 := hν'.injOn (ρm 1 mem1) mem1 (by rw [ρe 1 mem1, hκ.one, hν.one])
  have ρc : ContinuousOn ρ I := by
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    have hcl : IsClosed (ν '' (I ∩ C)) := ((isCompact_Icc.inter_right hC).image_of_continuousOn
      (hν.cont.mono inter_subset_left)).isClosed
    obtain ⟨Z, hZ, hZ'⟩ := continuousOn_iff_isClosed.1 hκ.cont _ hcl
    refine ⟨Z, hZ, ?_⟩
    rw [← hZ']
    ext r; constructor
    · rintro ⟨hr1, hr2⟩
      exact ⟨⟨ρ r, ⟨ρm r hr2, hr1⟩, ρe r hr2⟩, hr2⟩
    · rintro ⟨⟨y, hy, hye⟩, hr2⟩
      refine ⟨?_, hr2⟩
      have : y = ρ r := hν'.injOn hy.1 (ρm r hr2) (by rw [hye, ρe r hr2])
      rw [mem_preimage, ← this]; exact hy.2
  have mz : ∀ z ∈ Icc t 1, (z - t) / (1 - t) ∈ I := fun z hz => ⟨div_nonneg (by linarith [hz.1]) hd.le, (div_le_one hd).2 (by linarith [hz.2])⟩
  refine ⟨fun z => p + (1 - p) * ρ ((z - t) / (1 - t)), ?_, fun x hx y hy hxy => ?_, by simp [ρ0], ?_, fun z hz => ?_⟩
  · exact continuousOn_const.add (continuousOn_const.mul (ρc.comp (((continuous_id.sub continuous_const).div_const _).continuousOn) mz))
  · have := ρmono (mz x hx) (mz y hy) (div_le_div_of_nonneg_right (by linarith) hd.le)
    dsimp only; nlinarith
  · show p + (1 - p) * ρ ((1 - t) / (1 - t)) = 1
    rw [div_self hd.ne', ρ1]; ring
  · show F.run (p + (1 - p) * ρ ((z - t) / (1 - t))) = _
    rw [hrun _ (mz z hz), mul_div_cancel₀ _ hd.ne', add_sub_cancel]

/-- **The clock of the end of a simple curve which is an image.** -/
theorem image_clock {W F : Curve} {Φ : SphereMap} {t p : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hp : p ∈ Ico (0 : ℝ) 1)
    (hΦ : ContinuousOn Φ W.trace) (hF : F.Simple) (h : (W.part t 1).map Φ = F.part p 1) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc t 1) ∧ MonotoneOn f (Icc t 1) ∧ f t = p ∧ f 1 = 1 ∧ ∀ z ∈ Icc t 1, F.run (f z) = Φ (W.run z) :=
  image_clock' ht hp hΦ (fun a b ha hab hb => ⟨b, ⟨hab.le, le_rfl⟩, fun e =>
    hab.ne' (hF ⟨ha.trans hab.le, hb⟩ ⟨ha, hab.le.trans hb⟩ e)⟩) h

/-- The passage follows the path `G` on both sides of the time `x`. -/
def Runs (R : Passage) (G : ℝ → Sph) (x τ : ℝ) : Prop :=
  ∃ ε > 0, ∃ μ : ℝ → ℝ, ContinuousOn μ (Icc (x - ε) (x + ε)) ∧ StrictMonoOn μ (Icc (x - ε) (x + ε)) ∧ μ x = τ ∧
    ∀ z ∈ Icc (x - ε) (x + ε), pt (R.pos (μ z)) = G z

open scoped Classical in
/-- The listed points of the half-plane. -/
theorem exists_list : ∃ n : ℕ → ℕ, (denseList hWin fun j => planeList (n j)) ∧ ∀ i, planeList i ∈ H → n i = i := by
  have hd : DenseRange planeList := Classical.epsilon_spec (TopologicalSpace.exists_dense_seq ℂ)
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨i₀, h₀⟩ := hd.exists_mem_open hH ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩
  refine ⟨fun j => if planeList j ∈ H then j else i₀, ⟨?_, ?_⟩, fun i hi => ite_eq_left hi⟩
  · rintro _ ⟨j, rfl⟩
    dsimp only
    split_ifs with h
    · exact N7_3Fin.points_hWin ▸ h
    · exact N7_3Fin.points_hWin ▸ h₀
  · intro z hz
    have hz' : z ∈ H := N7_3Fin.points_hWin ▸ hz
    refine mem_closure_iff.2 fun O hO hzO => ?_
    obtain ⟨j, hj⟩ := hd.exists_mem_open (hO.inter hH) ⟨z, hzO, hz'⟩
    exact ⟨planeList j, hj.1, j, by dsimp only; rw [ite_eq_left hj.2]⟩

/-- **The rays along the old banks.** -/
def OldRay (d : Fusion) : Prop := ∀ (s : Side), ∀ x ∈ Ioo (0 : ℝ) 1, coverOut d.u ((oldBanks d s).run x) ∈ half →
  ∃ i, planeList i ∈ H ∧ ∃ τ, (lray d s i).localArc τ ∧ Runs (lray d s i) (coverOut d.u ∘ (oldBanks d s).run) x τ

theorem oldRay (h47 : N47_2Fin.Statement) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, glue (fusedAt K w g u) → OldRay (fusedAt K w g u) := by
  obtain ⟨hfam, -⟩ := N60_1Fin.family_ae h47 hK hw hu
  obtain ⟨n, hn, -⟩ := exists_list
  have hfine : ∀ᵐ g ∂w.field K, ∀ j, ∀ s : Side, N28_2Fin.Fine (around hWin (planeList (n j)))
      (halfRay (dual K) s.θ (w.outerSteps K) (planeList (n j)) (centeredOut (dual K) g)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun s => ?_
    refine ae_of_ae_map (N56_9Fin.meas_out (dual K)).aemeasurable (f := centeredOut (dual K))
      (p := fun g => N28_2Fin.Fine (around hWin (planeList (n i))) (halfRay (dual K) s.θ (w.outerSteps K) (planeList (n i)) g)) ?_
    rw [N56_9Fin.out_law]
    exact N43_2Fin.ae_fine_half (N47_2Fin.dual_flowing hK.1) (N47_2Fin.outerSteps_valid K w) (hn.1 (mem_range_self i))
  filter_upwards [(ae_ball_iff hfam.1).2 fun c hc => N59_1Fin.walk_rides hK.1 hw hn (hfam.2.1 c hc), hfine] with g hr hf hg s x hx hin
  set d := fusedAt K w g u with hd
  have hu' : d.u ∈ H := hu
  set O := oldBanks d s with hO
  have hOs : O.Simple := (hg.2.2.1.1.2.1.1.1 s).1
  have hΦ : ContinuousOn (coverOut d.u) O.trace := fun p hp =>
    (N59_2Fin.continuousAt_coverOut hu' fun e' => old_nz hg s (e' ▸ hp)).continuousWithinAt
  have ht : x / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  set t := x / 2 with htd
  have htx : t < x := by linarith [hx.1]
  obtain ⟨c, hc, hb, hF⟩ := old_word hu' hg s ht
  obtain ⟨hs1, hs2⟩ := hr c hc (by obtain ⟨T, hT, hrep⟩ := id hb; exact hrep.1) s
  obtain ⟨p, hp, he⟩ := hF hs1
  set F := c.front d.K d.w d.g s with hFd
  have hz : ∀ r ∈ Icc t 1, O.run r ≠ pt 0 := fun r hr e' => old_nz hg s (e' ▸ ⟨r, ⟨ht.1.le.trans hr.1, hr.2⟩, rfl⟩)
  have hp1 : p < 1 := by
    refine lt_of_le_of_ne hp.2 fun h1 => ?_
    subst h1
    have hh : ∀ r ∈ Icc t 1, F.run ((fun _ => (1 : ℝ)) r) = coverOut d.u (O.run r) := fun r hr => by
      have hq : (F.part 1 1).trace = {F.run 1} := by rw [part_tr F zero_le_one le_rfl le_rfl, Icc_self, image_singleton]
      have hs3 : (O.part t 1).trace ⊆ O.trace := by
        rw [part_tr O ht.1.le ht.2.le le_rfl]; rintro _ ⟨y, hy, rfl⟩; exact ⟨y, ⟨ht.1.le.trans hy.1, hy.2⟩, rfl⟩
      have hm : coverOut d.u (O.run r) ∈ ((O.part t 1).map (coverOut d.u)).trace := by
        rw [N4_1.trace_map_compact (N19_2.isCompact_trace O) hs3 hΦ, part_tr O ht.1.le ht.2.le le_rfl]
        exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      rw [he, hq] at hm
      exact hm.symm
    have := N59_2Fin.strict_clock hu' ht.1.le (monotoneOn_const) hh hOs hz ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2
    exact lt_irrefl _ this
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := image_clock ⟨ht.1.le, ht.2⟩ ⟨hp.1, hp1⟩ hΦ hs1 he
  have f5' : ∀ z ∈ Icc t 1, F.run (f z) = coverOut d.u (O.run z) := f5
  have f6 := N59_2Fin.strict_clock hu' ht.1.le f2 f5 hOs hz
  have hxm : x ∈ Icc t 1 := ⟨htx.le, hx.2.le⟩
  have hy : f x ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans_lt (f3 ▸ f6 ⟨le_rfl, ht.2.le⟩ hxm htx), f4 ▸ f6 hxm ⟨ht.2.le, le_rfl⟩ hx.2⟩
  obtain ⟨j, τ, hτ, ε, hε, σ, hσ, hfol⟩ := hs2 (f x) hy (by rw [f5 x hxm]; exact hin)
  have hj : planeList (n j) ∈ H := N7_3Fin.points_hWin ▸ hn.1 (mem_range_self j)
  have hloc : (lray d s (n j)).localArc τ := (N28_2Fin.Fine.isPath (p := .flow (dual K) 0 0) (θ := s.θ) (j := 0) (hf j s)).arc τ hτ
  refine ⟨n j, hj, τ, hloc, ?_⟩
  · have hN : Ioo t 1 ∈ 𝓝 x := Ioo_mem_nhds htx hx.2
    have hfc : ContinuousAt f x := (f1.mono Ioo_subset_Icc_self).continuousAt hN
    have h1 : ∀ᶠ z in 𝓝 x, f z ∈ Icc (f x - ε) (f x + ε) := hfc.eventually (Icc_mem_nhds (by linarith) (by linarith))
    have h2 : ∀ᶠ z in 𝓝 x, coverOut d.u (O.run z) ∈ half := by
      have : ContinuousAt (fun z => F.run (f z)) x := (run_cont F).continuousAt.comp hfc
      filter_upwards [this.eventually (N17_2Far.isOpen_half.mem_nhds (show F.run (f x) ∈ half by rw [f5' x hxm]; exact hin)), hN] with z hz1 hz2
      rwa [← f5 z ⟨hz2.1.le, hz2.2.le⟩]
    have h0 : ∀ᶠ z in 𝓝 x, σ (f z) ∈ (lray d s (n j)).I := by
      obtain ⟨δ, hδ, hI, -⟩ := hloc
      have h5 : ContinuousAt σ (f x) := hfol.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
      have h6 : Tendsto (fun z => σ (f z)) (𝓝 x) (𝓝 τ) := hσ ▸ h5.tendsto.comp hfc
      exact (h6.eventually (Icc_mem_nhds (by linarith) (by linarith))).mono fun z hz => hI hz
    obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and (Filter.inter_mem hN h0)))
    have hm : ∀ z ∈ Icc (x - η / 2) (x + η / 2), z ∈ Metric.ball x η := fun z hz => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
    have hI : ∀ z ∈ Icc (x - η / 2) (x + η / 2), z ∈ Icc t 1 := fun z hz => Ioo_subset_Icc_self (hηs z (hm z hz)).2.2.1
    refine ⟨η / 2, by linarith, σ ∘ f, hfol.cont.comp (f1.mono hI) fun z hz => (hηs z (hm z hz)).1,
      fun a ha b hb hab => hfol.mono (hηs a (hm a ha)).1 (hηs b (hm b hb)).1 (f6 (hI a ha) (hI b hb) hab), hσ, fun z hz => ?_⟩
    have h3 := hfol.pos (f z) (hηs z (hm z hz)).1
    have h4 := (hηs z (hm z hz)).2.1
    have h5 : (lray d s (n j)).pos (σ (f z)) = Xr (dual K) s.θ (w.outerSteps K) (planeList (n j)) (centeredOut (dual K) g) (σ (f z)) :=
      N43_1Fin.ray_pos_eq (hf j s) (hηs z (hm z hz)).2.2.2
    show pt ((lray d s (n j)).pos (σ (f z))) = coverOut d.u (O.run z)
    rw [h5, h3]
    show pt (value (F.run (f z))) = _
    rw [f5' z (hI z hz), N59_1Fin.half_val h4]

end IGBlueprint.Lib.N65_3Fin
