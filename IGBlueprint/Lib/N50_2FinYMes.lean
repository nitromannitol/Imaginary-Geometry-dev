import IGBlueprint.Lib.N50_2FinYNul

/-!
# Node 50.2, step `LowStep`: the random disks of two typical marks are measurable

`up_dat`: the chosen disk of the future with the label `y`: the place `plq` of the target `u` is measurable. `lo_dat`: the chosen disk of the past with the
label `x`, read from the field with exchanged colours. `gen_two`: for almost every factor `l`, the coordinate of `plq + l v` in the disk of the past has a good norm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw Fit dsa inR lawR prj swp law_swp measurable_swp raw rwa' cel_of disk_ex same_window dl)
open Function (invFunOn)
open SupercriticalConformalCovariance (IsConformalBijection)

/-- The place of the target `u` in the disk of the lens `l` at the mark `z`, if the chart has the norm one at `y`. -/
def plq (l : Lens) (z y u : ℂ) : ℂ := prj l z (‖invFunOn (prj l z) H y‖ * u)

section Det
variable {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i : ℕ} {l l' : Lens} {w : ℂ}

theorem prj_conf (G : Geo k q L R c) (hl : Fit k (L i) (R i) l) : IsConformalBijection (prj l (q i)) H (points (l.window (q i))) := by
  have hb := N36_2Fin.prj_bij G hl
  refine ⟨(N36_2Fin.prj_diff hl.1.1.1).add_const _, ?_⟩
  rw [N34_5FinPrj.points_window]
  exact ⟨fun x hx => mem_image_of_mem _ (hb.mapsTo hx), fun x hx y hy e => hb.injOn hx hy (add_right_cancel e), by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hb.surjOn hx
    exact ⟨v, hv, rfl⟩⟩

/-- The chart is read from the chosen disk. -/
theorem prj_same (G : Geo k q L R c) (hl : Fit k (L i) (R i) l) (hw : w ∈ points (l.window (q i))) :
    EqOn (prj l (q i)) (prj (dsa k (q i) w (L i) (R i)) (q i)) H := fun x hx => by
  obtain ⟨h1, h2⟩ := same_window G hl hw
  show _ + _ = _ + _
  rw [(N36_2Fin.lens_same G hl (disk_ex G h1).1 h2).1 hx]

theorem inv_congr {F G : ℂ → ℂ} {V : Set ℂ} (h : EqOn F G H) (hb : BijOn F H V) {y : ℂ} (hy : y ∈ V) : invFunOn F H y = invFunOn G H y := by
  obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
  have hb' : InjOn G H := fun a ha b hb' e => hb.injOn ha hb' (by rw [h ha, h hb', e])
  have e1 : invFunOn F H (F x) = x := hb.injOn.leftInvOn_invFunOn hx
  have e2 : invFunOn G H (G x) = x := hb'.leftInvOn_invFunOn hx
  rw [e1, h hx, e2]

end Det

variable {K : ℝ} {z : ℂ} {L R : PlaneField → Ray}

/-- **The chosen disk**: its chart is measurable and conformal. -/
theorem dsk_dat (I : Inp) (hK : narrow K) (T : Two (dual K) z L R) (w : ℂ) :
    (∀ x ∈ H, AEMeasurable (fun h => prj (dsa (dual K) z w (L h) (R h)) z x) (lawR (dual K) z w)) ∧
      ∀ᵐ h ∂lawR (dual K) z w, IsConformalBijection (prj (dsa (dual K) z w (L h) (R h)) z) H (points ((dsa (dual K) z w (L h) (R h)).window z)) ∧
        w ∈ points ((dsa (dual K) z w (L h) (R h)).window z) := by
  have hk := flw hK.1
  have C := cel_of I.h343 I.h344 hk T w
  obtain ⟨q, L', R', i, S, T', rfl, rfl, rfl⟩ := N36_2Fin.exists_list hk T
  have g : ∀ᵐ h ∂lawR (dual K) (q i) w, Fit (dual K) (L' i h) (R' i h) (dsa (dual K) (q i) w (L' i h) (R' i h)) ∧
      IsConformalBijection (prj (dsa (dual K) (q i) w (L' i h) (R' i h)) (q i)) H (points ((dsa (dual K) (q i) w (L' i h) (R' i h)).window (q i))) ∧
        w ∈ points ((dsa (dual K) (q i) w (L' i h) (R' i h)).window (q i)) := by
    filter_upwards [ae_restrict_of_ae (N36_2Fin.geo_ae I.h343 I.h344 hk S T'), ae_restrict_mem₀ (N36_2Fin.inR_null hk T w)] with h G hin
    obtain ⟨hd, hw⟩ := disk_ex (i := i) (L := (L' · h)) (R := (R' · h)) G hin
    exact ⟨hd, prj_conf (i := i) (L := (L' · h)) (R := (R' · h)) G hd, hw⟩
  exact ⟨fun x hx => N48_2Fin.prj_meas C.code (g.mono fun h a => a.1.1.1.1) _ hx, g.mono fun h a => a.2⟩

/-- **The place is measurable.** -/
theorem up_dat (I : Inp) (hK : narrow K) (T : Two (dual K) z L R) (y : ℂ) {u : ℂ} (hu : u ∈ H) :
    AEMeasurable (fun h => plq (dsa (dual K) z y (L h) (R h)) z y u) (lawR (dual K) z y) := by
  obtain ⟨m, c⟩ := dsk_dat I hK T y
  have h1 := N48_2Fin.rnd_inv (F := fun h => prj (dsa (dual K) z y (L h) (R h)) z) (V := fun h => points ((dsa (dual K) z y (L h) (R h)).window z))
    (y := fun _ => y) m aemeasurable_const (c.mono fun h a => a.2) (c.mono fun h a => a.1)
  refine N48_2Fin.rnd_val (F := fun h => prj (dsa (dual K) z y (L h) (R h)) z)
    (p := fun h => (‖invFunOn (prj (dsa (dual K) z y (L h) (R h)) z) H y‖ : ℂ) * u) m ?_ ?_ (c.mono fun h a => a.1.1.continuousOn)
  · exact (Complex.measurable_ofReal.comp_aemeasurable h1.norm).mul_const u
  · filter_upwards [c] with h a
    have m1 : invFunOn (prj (dsa (dual K) z y (L h) (R h)) z) H y ∈ H := Function.invFunOn_mem (a.1.2.surjOn a.2)
    exact N36_2Fin.Scl.smul_H (norm_pos_iff.2 fun e => by rw [e] at m1; exact lt_irrefl (0:ℝ) m1) hu

/-- The field of the chosen disk of the past, read from the field with exchanged colours. -/
def glo (k : ℝ) (z x : ℂ) (L R : PlaneField → Ray) (h : PlaneField) : HField := signedIn k (rwa' k z x L R (swp k h))

theorem meas_in (k : ℝ) : Measurable (signedIn k) := by
  rw [funext (N48_1Fin.in_exch k)]
  exact N7_1F.measurable_neg_fld.comp (N43_3Fin.meas_exch _)

theorem glo_meas (I : Inp) (hK : narrow K) (T : Two (dual K) z L R) (x : ℂ) :
    AEMeasurable (rwa' (dual K) z x L R) (lawR (dual K) z x) := (cel_of I.h343 I.h344 (flw hK.1) T x).given.2.1

/-- **The coordinate of the shifted place is generic**, for the chosen disks of two marks. -/
theorem gen_two (I : Inp) (hK : narrow K) {z₁ z₂ : ℂ} {L₁ R₁ L₂ R₂ : PlaneField → Ray} (T₁ : Two (dual K) z₁ L₁ R₁) (T₂ : Two (dual K) z₂ L₂ R₂)
    (y x : ℂ) {u v : ℂ} (hu : u ∈ H) (hv : v ≠ 0) {B : Set (ℝ × HField)} (mB : MeasurableSet B)
    (hB : ∀ᵐ g ∂(criticalPair K).field K, ∀ᵐ t ∂(volume : Measure ℝ), (t, g) ∉ B) :
    ∀ᵐ l ∂(volume : Measure ℂ), ∀ᵐ h ∂plaw (sd (dual K)), h ∈ inR (dual K) z₁ y → swp (dual K) h ∈ inR (dual K) z₂ x →
      plq (dsa (dual K) z₁ y (L₁ h) (R₁ h)) z₁ y u + l * v ∈
          points ((dsa (dual K) z₂ x (L₂ (swp (dual K) h)) (R₂ (swp (dual K) h))).window z₂) →
        (‖invFunOn (prj (dsa (dual K) z₂ x (L₂ (swp (dual K) h)) (R₂ (swp (dual K) h))) z₂) H
          (plq (dsa (dual K) z₁ y (L₁ h) (R₁ h)) z₁ y u + l * v)‖⁻¹, glo (dual K) z₂ x L₂ R₂ h) ∉ B := by
  have hk := flw hK.1
  have hP := isProb_plaw (good hk)
  have n₁ := N36_2Fin.inR_null hk T₁ y
  have n₂ := N36_2Fin.inR_null hk T₂ x
  have mp : MeasurePreserving (swp (dual K)) (plaw (sd (dual K))) (plaw (sd (dual K))) := ⟨measurable_swp hk, law_swp hk⟩
  have n₃ : NullMeasurableSet (swp (dual K) ⁻¹' inR (dual K) z₂ x) (plaw (sd (dual K))) := n₂.preimage mp.quasiMeasurePreserving
  set E := inR (dual K) z₁ y ∩ swp (dual K) ⁻¹' inR (dual K) z₂ x with hE
  set μ := (plaw (sd (dual K))).restrict E with hμ
  have nE : NullMeasurableSet E (plaw (sd (dual K))) := n₁.inter n₃
  have a₁ : μ ≪ lawR (dual K) z₁ y := (Measure.restrict_mono inter_subset_left le_rfl).absolutelyContinuous
  have a₂ : Measure.QuasiMeasurePreserving (swp (dual K)) μ (lawR (dual K) z₂ x) :=
    mp.quasiMeasurePreserving.restrict (t := inR (dual K) z₂ x) (fun h hh => hh.2)
  obtain ⟨m₂, c₂⟩ := dsk_dat I hK T₂ x
  have hB' : ∀ᵐ h ∂μ, ∀ᵐ t ∂(volume : Measure ℝ), (t, glo (dual K) z₂ x L₂ R₂ h) ∉ B := by
    have h1 : ∀ᵐ g ∂Word.bare.field K, ∀ᵐ t ∂(volume : Measure ℝ), (t, reverseSigned K g) ∉ B := by
      rw [← N48_1Fin.law_rev (by linarith [hK.1])] at hB
      exact ae_of_ae_map (N48_1Fin.meas_revSigned K).aemeasurable hB
    have h2 := neg_J hK.1 h1
    have h3 := (cel_of I.h343 I.h344 hk T₂ x).ae hk h2
    filter_upwards [a₂.ae h3] with h h4
    have e2 : ∀ g : HField, reverseSigned K (-g) = signedIn (dual K) g := fun g => by rw [N48_1Fin.rev_exch, N48_1Fin.in_exch, neg_neg]
    rw [e2] at h4
    exact h4
  have key := fub (μ := μ) (F := fun h => prj (dsa (dual K) z₂ x (L₂ (swp (dual K) h)) (R₂ (swp (dual K) h))) z₂)
    (V := fun h => points ((dsa (dual K) z₂ x (L₂ (swp (dual K) h)) (R₂ (swp (dual K) h))).window z₂))
    (fun ζ hζ => (m₂ ζ hζ).comp_quasiMeasurePreserving a₂) ((a₂.ae c₂).mono fun h a => a.1)
    (p := fun h => plq (dsa (dual K) z₁ y (L₁ h) (R₁ h)) z₁ y u) ((up_dat I hK T₁ y hu).mono_ac a₁)
    (g := glo (dual K) z₂ x L₂ R₂) ((meas_in _).comp_aemeasurable ((glo_meas I hK T₂ x).comp_quasiMeasurePreserving a₂)) mB hB' hv
  filter_upwards [key] with l hl
  filter_upwards [(ae_restrict_iff'₀ nE).1 hl] with h h1 h2 h3 h4
  exact h1 ⟨h2, h3⟩ h4

end IGBlueprint.Lib.N50_2Fin.LowY
