import IGBlueprint.Lib.N37_2FinHar
import IGBlueprint.Lib.N37_2FinKer

/-!
# Node 37.2: the clauses at a free tip

`tip_fix`: for one sample, the clauses of `ConeSample.tip` follow from: the mark is off the tip, the tip is off the closure of the
first ray, the tip is good (`Gd`), and the residual vanishes at the bank in all charts at the tip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.PlaneTurn N22_1Fin N25_1Fin N30_4FinSMe N30_4Fin

variable {p : Seed} {U W : Window} {γ : Ray} {k : ℕ} {t θ : ℝ} {R₀ : Set ℂ}

/-- The seen part of the ray, on one level. -/
theorem front_trace (hγ : Rg p U γ) (ht : t ≤ Ray.endTime U γ k) : (Ray.front U 0 γ t).finiteTrace = (γ k).trace t := by
  have h1 := N30_3FinAdv.front_eq (U := U) (z := 0) (by rw [N25_6Fin.around_zero]; exact hγ) t
  rw [N25_6Fin.around_zero] at h1
  rw [h1]
  have h2 : (γ (N30_2Cpl.clockLevel U γ t)).trace t = (γ k).trace t :=
    (levels_past hγ (Rg.clock_le ⟨k, ht⟩) ht).trace le_rfl
  rw [h2]
  simp

/-- The small caps at the tip are charts of the remaining domain at its boundary. -/
theorem tip_chart (hr : Rr (γ k) t) (hγ : Rg p U γ) (ht : t ≤ Ray.endTime U γ k) (hη : (γ k).η t ∈ points U)
    (hR₀ : (γ k).η t ∉ closure R₀) (hW : points W = points U \ (R₀ ∪ (Ray.front U 0 γ t).finiteTrace)) :
    ∀ᶠ j in atTop, bankChart (points W) (2 * rad j) ((γ k).capMap p t (rad j)) := by
  have hg : (γ k).geometricTo t := (hγ.adm k).geometricTo_le ht
  have hO : IsOpen (points U \ closure R₀) := U.isOpen.sdiff isClosed_closure
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO _ ⟨hη, hR₀⟩
  filter_upwards [ev_near hr p hε, ev_eight] with j h1 h8
  obtain ⟨hd, hi, -⟩ := capMap_conf (p := p) hg (rad_pos j) h8
  have hR := rad_pos j
  refine ⟨by linarith, hd, hi, fun w hw => ?_, fun x hx L hL hLc => ?_⟩
  · obtain ⟨h2, h3⟩ := h1 w hw
    have h4 := hb (show _ ∈ ball _ ε by rw [mem_ball, dist_eq_norm]; exact h3)
    rw [hW, front_trace hγ ht]
    exact ⟨h4.1, fun h => h.elim (fun h => h4.2 (subset_closure h)) h2⟩
  · obtain ⟨v, hv, hvt⟩ := capMap_bank (p := p) hg hR h8 hx
    have h5 : v ∉ L := fun h => by
      have := hL h
      rw [hW, front_trace hγ ht] at this
      exact this.2 (Or.inr hv)
    exact (hvt.mono_left (nhdsWithin_mono _ fun w hw => hw.1)).eventually (hLc.isClosed.isOpen_compl.mem_nhds h5)

/-- **The clauses at a free tip for one sample.** -/
theorem tip_fix (hp : p.good) (hγ : Rg p U γ) (h M : Fld U) (ht : t < Ray.endTime U γ k) (hX : (γ k).X t ∈ Ioo 0 (2 * π))
    (hG : Gd p 0 θ (γ k) h t) (hη : (γ k).η t ∈ points U) (hR₀ : (γ k).η t ∉ closure R₀)
    (hW : points W = points U \ (R₀ ∪ (Ray.front U 0 γ t).finiteTrace)) (hM : HarmonicDist M (points W))
    (hres : ∀ j, 8 * rad j < 1 → bankChart (points W) (2 * rad j) ((γ k).capMap p t (rad j)) →
      Nice (2 * rad j) (pullAdd (hCap (2 * rad j)) ((γ k).capMap p t (rad j)) (fun _ => 0) (h - M))) :
    let e := Ray.atClock U γ t
    ∀ᶠ j : ℕ in atTop, let R := (1/2 : ℝ)^j; let o := e.tipChart p t R; let C := e.capField p t R 0 θ
      o.valid ∧ o.unforced ∧ o.calibration p.q p.b p.C = 0 ∧ MapsTo (e.capMap p t R) (halfDisk (2*R)) (points W) ∧
      oddAcross (2*R) (hvalue (C M) - Word.bare.mean p.q) ∧
      ∃ s > t, Ray.live U γ s ∧ let b := (Ray.atClock U γ s).inward t
        o.time b = (s-t).toNNReal ∧ o.cut b = capGraph p.q (.bare,R,⟨hCap (2*R),C h⟩) := by
  intro e
  set E := Ray.endTime U γ k with hE
  have hl : Ray.live U γ t := ⟨k, ht.le⟩
  have hr : Rr (γ k) t := by
    have := rr_level (s := t) hγ ht.le (le_refl E)
    rwa [show (γ k).absolute E = γ k from (hγ.adm k).1.2.2] at this
  have hg : (γ k).geometricTo t := (hγ.adm k).geometricTo_le ht.le
  have hpb : SamePast (γ k) e t := N30_4FinSMe.clock_past hγ le_rfl hl ht.le
  have hWU : W ≤ U := by show points W ⊆ points U; rw [hW]; exact sdiff_subset
  have hgeo : (γ k).geometricTo E := (hγ.adm k).geometricTo_le le_rfl
  filter_upwards [hG hX, tip_chart hr hγ ht.le hη hR₀ hW, ev_eight, ev_valid (e := γ k) hp hr.X_mem,
    ev_time hr hgeo ht p (sub_pos.2 ht)] with j h1 h2 h8 hv hτ
  have hch : e.tipChart p t (rad j) = (γ k).tipChart p t (rad j) := (tipChart_congr hpb p _).symm
  have hcm : ∀ q : Fld U, (γ k).capMap p t (rad j) = e.capMap p t (rad j) ∧
      (γ k).capField p t (rad j) 0 θ q = e.capField p t (rad j) 0 θ q := fun q => capField_congr hpb p (rad j) 0 θ q
  set τ := ((γ k).tipChart p t (rad j)).time ((γ k).inward t) with hτd
  have hτ0 : 0 < (τ : ℝ) := by exact_mod_cast (exit_tip hr p (rad_pos j) h8).1
  have hτE : t + (τ : ℝ) ≤ E := by linarith
  have hl' : Ray.live U γ (t + τ) := ⟨k, hτE⟩
  have hpt : SamePast (γ k) (Ray.atClock U γ (t + τ)) (t + τ) := N30_4FinSMe.clock_past hγ le_rfl hl' hτE
  have hcut := cut_congr hr (rr_clock hγ (by linarith : t ≤ t + (τ : ℝ)) hl') p (rad_pos j) h8 hpt
  rw [← tipChart_congr (hpt.mono (by linarith)) p (rad j)] at hcut
  have ho : (e.tipChart p t (rad j)).valid ∧ (e.tipChart p t (rad j)).unforced := by rw [hch]; exact hv
  refine ⟨ho.1, ho.2, calibration_op hp (tipChart_eq e p t (rad j)) ho.1 ho.2, ?_, ?_, t + τ, by linarith, hl', ?_, ?_⟩
  · show MapsTo (e.capMap p t (rad j)) _ _
    rw [← (hcm h).1]; exact h2.2.2.2.1
  · show oddAcross (2 * rad j) (hvalue (e.capField p t (rad j) 0 θ M) - _)
    rw [← (hcm M).2]
    exact odd_of_res hg (rad_pos j) h8 θ hWU h2.2.2.2.1 hM h1.2 (hres j h8 h2)
  · show (e.tipChart p t (rad j)).time _ = _
    rw [hch, hcut.1, add_sub_cancel_left, Real.toNNReal_coe]
  · show (e.tipChart p t (rad j)).cut _ = capGraph p.q (.bare, rad j, ⟨hCap (2 * rad j), e.capField p t (rad j) 0 θ h⟩)
    rw [hch, hcut.2, h1.1, (hcm h).2]

end IGBlueprint.Lib.N37_2Fin
