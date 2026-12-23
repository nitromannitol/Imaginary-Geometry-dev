import IGBlueprint.Lib.N72_5FinBnd
import IGBlueprint.Lib.N72_5FinEll
import IGBlueprint.Lib.N72_5FinArg
import IGBlueprint.Lib.N57_2FinTai

/-!
# Node 72.5, the walks: the band on the cover

`Pic.liftAt`, `Pic.enc`: the prefix and its band on the cover. `Pic.side`: each side is the image under `fc` of the end of the curve of a long program;
`Tl` is the common clock.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin.Fo (ze)

/-- `B` is the image of the end of `R` from `c` on, with the clock `γ`. -/
structure Tl (R B : Curve) (c : ℝ) (f : SphereMap) (γ : ℝ → ℝ) : Prop where
  mem : c ∈ Ico (0 : ℝ) 1
  cont : ContinuousOn γ (Icc c 1)
  mono : StrictMonoOn γ (Icc c 1)
  zero : γ c = 0
  one : γ 1 = 1
  run : ∀ o ∈ Icc c 1, B.run (γ o) = f (R.run o)
  part : ∀ q ∈ Icc c 1, ∀ w ∈ Icc q 1, B.part (γ q) (γ w) = (R.part q w).map f

/-- The clock of an end and its image. -/
theorem exists_tl {R : Curve} {c : ℝ} {f : SphereMap} (hc : c ∈ Ico (0 : ℝ) 1) (hn : R.run 1 ≠ R.run 0)
    (hf : ContinuousOn f (R.part c 1).trace) (hi : InjOn f (R.part c 1).trace) : ∃ γ, Tl R ((R.part c 1).map f) c f γ := by
  obtain ⟨τ, hτ⟩ := N57_2Fin.exists_rest (c := R) ⟨1, ⟨zero_le_one, le_rfl⟩, hn⟩ ⟨hc.1, hc.2.le⟩ ⟨zero_le_one, le_rfl⟩ hc.2
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen hf hi
  have hm : ∀ o ∈ Icc c 1, τ o ∈ unitInterval := fun o ho => ⟨by rw [← hτ.zero]; exact hτ.mono.monotoneOn ⟨le_rfl, hc.2.le⟩ ho ho.1, by
    rw [← hτ.one]; exact hτ.mono.monotoneOn ho ⟨hc.2.le, le_rfl⟩ ho.2⟩
  refine ⟨σ ∘ τ, hc, hσ.cont.comp_continuousOn hτ.cont, fun a ha b hb h => hσ.mono (hm a ha) (hm b hb) (hτ.mono ha hb h), ?_, ?_, fun o ho => ?_, fun q hq w hw => ?_⟩
  · show σ (τ c) = 0; rw [hτ.zero, hσ.zero]
  · show σ (τ 1) = 1; rw [hτ.one, hσ.one]
  · show ((R.part c 1).map f).run (σ (τ o)) = _
    rw [hσ.run _ (hm o ho), hτ.run o ho]
  · have hw' : w ∈ Icc c 1 := ⟨hq.1.trans hw.1, hw.2⟩
    show ((R.part c 1).map f).part (σ (τ q)) (σ (τ w)) = _
    rw [hσ.part (hm q hq) (hm w hw') (hτ.mono.monotoneOn hq hw' hw.1)]
    congr 1
    exact hτ.part hq hw' hw.1

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {t : ℝ≥0} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {a b : ℂ → ℝ}
  {g : HField} {d : Candidate} {σ : ℝ}

/-- The prefix on the cover. -/
abbrev upX (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c : ℝ) (n : ℕ) (g : HField) (σ : ℝ) : Curve :=
  ((graphPath p.K (vw p e l M c n) g).part 0 σ).map (Lc (el e l n))

/-- The band on the cover. -/
abbrev upW (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c : ℝ) (n : ℕ) (g : HField) (d : Candidate) : BankPair :=
  (sd d p.K (vw p e l M c n) g).projected (Lc (el e l n))

namespace Pic

variable (h : Pic p S x t e l M c n a b g d σ)
include h

theorem part_sub : ((graphPath p.K (vw p e l M c n) g).part 0 σ).trace ⊆ closure half :=
  N72_2Fin.part_trace h.sub ⟨h.pos.le, h.lt.le⟩

theorem liftAt : N72_3Fin.LiftAt x.1 t (upX p e l M c n g σ) := by
  have hs := h.frm.slt
  have hc := hs.cont.mono h.part_sub
  obtain ⟨f1, -, f3⟩ := N7_4Fin.map_facts' hc
  have hst : ((graphPath p.K (vw p e l M c n) g).part 0 σ).start = pt 0 := by
    have h1 := N17_1Fin.part_run (graphPath p.K (vw p e l M c n) g) ⟨h.pos.le, h.lt.le⟩ (u := 0) ⟨le_rfl, zero_le_one⟩
    rw [mul_zero] at h1
    exact h1.trans h.beg
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine f1.trans ?_
    rw [show ((graphPath p.K (vw p e l M c n) g).part 0 σ).run 0 = pt 0 from hst, hs.root]
  · rw [f3]; exact image_subset_iff.2 fun y hy => hs.maps (h.part_sub hy)
  · rw [f3]; rintro ⟨y, -, hy⟩; exact Slt.nz y hy
  · rw [h.arc]
    have h1 : ContinuousOn coneProjection (Lc (el e l n) '' ((graphPath p.K (vw p e l M c n) g).part 0 σ).trace) := by
      rintro _ ⟨y, -, rfl⟩
      rw [N72_3Fin.cone_eq]
      exact (N57_2Fin.cov_cont 1 (Slt.nz y)).continuousWithinAt
    rw [N60_4Fin.map_comp hc h1]
    exact N17_2Chart.map_congr h.part_sub fun y hy => h.frm.cone hy

theorem enc : (upW p e l M c n g d).encloses (upX p e l M c n g σ) := by
  have hs := h.frm.slt
  obtain ⟨b1, b2, b3⟩ := h.chd.band h.sub
  rw [h.sig] at b1
  exact (band_up hs.cont hs.injO hs.maps hs.mapsO (fun z hz => hs.holo hz) hs.open_img b1 b2 b3).1

/-- **The sides are images of the ends of tested walks.** -/
theorem side (s : Side) : ∃ q₀ γ, Tl (lc d p.K (vw p e l M c n) g s) (upW p e l M c n g d s) q₀ (fc (el e l n) d.x) γ ∧
    (lc d p.K (vw p e l M c n) g s).part 0 q₀ = (d.slit p.K (vw p e l M c n) g).state.past ∧
    (lc d p.K (vw p e l M c n) g s).part q₀ 1 = (d.walks p.K (vw p e l M c n) g s).map (d.slit p.K (vw p e l M c n) g).state.chart := by
  have hs := h.frm.slt
  have hd := h.chd
  set v := vw p e l M c n with hv
  have hwc := hd.slt.geo.cont.mono (hd.walk_sub s)
  have hj : (d.slit p.K v g).state.past.finish = ((d.walks p.K v g s).map (d.slit p.K v g).state.chart).start := by
    refine Eq.trans ?_ (N7_4Fin.map_facts' hwc).1.symm
    have h1 : (d.walks p.K v g s).run 0 = pt 0 := by
      obtain ⟨-, -, h1, h2, -⟩ := hd.cmp.2.1
      cases s
      · exact h1.1
      · exact h2.1
    rw [h1, hd.slt.geo.tip]
  obtain ⟨q₀, hq, a1, a2⟩ := N60_4Fin.join_split hj
  rw [← hd.res s] at a1 a2
  have hq1 : q₀ < 1 := hq.2.lt_of_ne fun e1 => by
    rw [e1, N60_4Fin.part_all] at a1
    have h1 := hd.slt.tip
    rw [← a1, hd.fin s] at h1
    exact N17_2Comp.pole_not_mem_half h1
  have hRs : ((lc d p.K v g s).part q₀ 1).trace ⊆ closure half := (N30_1Subparts.trace_part_subset hq.1 hq.2 le_rfl).trans (hd.sub s)
  obtain ⟨γ, hγ⟩ := exists_tl (R := lc d p.K v g s) (f := fc (el e l n) d.x) ⟨hq.1, hq1⟩ (by
    show (lc d p.K v g s).finish ≠ (lc d p.K v g s).start
    rw [hd.fin s, hd.beg s]; exact OnePoint.infty_ne_coe _) ((hs.fc_cont d.x).mono hRs) ((hs.fc_inj d.x).mono hRs)
  refine ⟨q₀, γ, ?_, a1, a2⟩
  have e1 : upW p e l M c n g d s = ((lc d p.K v g s).part q₀ 1).map (fc (el e l n) d.x) := by
    show ((((d.walks p.K v g s).map (d.slit p.K v g).state.chart).map (fr d.x)).map (Lc (el e l n))) = _
    rw [← a2, N60_4Fin.map_comp (turn_fr d.x).cont.continuousOn (hs.cont.mono ?_)]
    · rfl
    · rintro _ ⟨y, hy, rfl⟩; exact (turn_fr d.x).maps' (hRs hy)
  rw [e1]; exact hγ

end Pic

end IGBlueprint.Lib.N72_5Fin
