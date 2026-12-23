import IGBlueprint.Lib.N72_7FinFflMob
import IGBlueprint.Lib.N72_7FinFflTip

/-!
# Node 72.7, `FlowStep`: one stage at a time

`One v a T`: the facts used on a regular stage `a` of the word `v` at a time `0 < T ≤ life`: the stopped chain (`Cut`), the visits which hide real points
(`hit`), the chart at time `T`, the tip and its only preimage, and the transported word.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.N17_2Chart (mem_half)
open IGBlueprint.Lib.N13_1Fin (Sem)
open IGBlueprint.Lib.N27_4Fin (zipMap pt_zip pt_bar trace_eta)
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)

/-- The driver on the line. -/
abbrev dr (a : Stage) : ℝ → ℝ := a.toDrive.realDriver

structure One (v : Word) (a : Stage) (T : ℝ≥0) : Prop where
  drv : Drv (dr a) T
  cut : Cut (dr a) T (a.η '' Icc 0 T) (a.zipChart T)
  hit : ∀ (s : Side), ∀ x ∈ s.ray, ¬ Al (dr a) T x → ∃ t ≤ T, ∃ y : ℝ, a.η t = y ∧ s.sign * x ≤ s.sign * y
  sem : Sem (a.zipChart T)
  inf : a.zipChart T pole = pole
  st : a.η 0 = 0
  np : ∀ x : ℝ, a.zipChart T (realPt x) ≠ pole
  tip : a.zipChart T (pt 0) = pt (a.η T)
  tipu : ∀ p ∈ closure half, a.zipChart T p = pt (a.η T) → p = pt 0
  word : a.reword v T = pushed v (dr a) T
  ord : v.ordered → (a.reword v T).ordered

variable {v : Word} {a : Stage} {T : ℝ≥0}

theorem hit_of (h : Reg v a) (ht : (T : ℝ≥0∞) ≤ a.life) {s : Side} {x : ℝ} (hx : x ∈ s.ray) (hd : ¬ Al (dr a) T x) :
    ∃ t ≤ T, ∃ y : ℝ, a.η t = y ∧ s.sign * x ≤ s.sign * y := by
  have hdead : ¬ a.toDrive.exposed x T := hd
  have hW : Continuous a.W := h.fr.1
  obtain ⟨r, hr⟩ : ∃ r, a.toDrive.swallows x r := by
    have hx' : 0 < s.sign * x := hx
    cases s
    · have h3 : 0 < -x := by simpa [Side.sign] using hx'
      obtain ⟨r, h4, h5, h6, h7⟩ := N2_6.exists_swallows_of_not_exposed (N15_2.negDrive a.toDrive)
        hW.neg (x := -x) (by show -a.W 0 < -x; rw [h.zero, neg_zero]; exact h3) (T := T)
        (fun h4 => hdead ((N15_2.exposed_negDrive _ _ _).1 h4)) ht
      exact ⟨r, h4, h5, fun h8 => h6 ((N15_2.exposed_negDrive _ _ _).2 h8),
        fun q hq => (N15_2.exposed_negDrive _ _ _).1 (h7 q hq)⟩
    · have h3 : 0 < x := by simpa [Side.sign] using hx'
      exact N2_6.exists_swallows_of_not_exposed a.toDrive hW (by rw [h.zero]; exact h3) hdead ht
  have hrt : r ≤ T := by
    by_contra h4
    exact hdead (hr.2.2.2 T (not_le.1 h4))
  obtain ⟨h5, h6⟩ := N2_8.swallow_record h.gen.1 hW h.zero h.inj hx hr
  refine ⟨r, hrt, (a.η r).re, Complex.ext rfl (by rw [Complex.ofReal_im]; exact h5.1), ?_⟩
  rwa [abs_ray hx, abs_ray h5.2.1] at h6

theorem one_of (h : Reg v a) (ht0 : 0 < T) (ht : (T : ℝ≥0∞) ≤ a.life) : One v a T := by
  have hg := h.geo ht0 ht
  obtain ⟨W, rfl, hd, -, -, -, hw, ho⟩ := h.alive ht0 ht
  obtain ⟨b, hb, hbW, hbη, hbZ, hbs, hbr⟩ := h.exists_fine ht0 ht
  have hcut := cut_of hb.good ht0
  have e1 : b.η '' Icc 0 T = a.η '' Icc 0 T := image_congr fun u hu => hbη u hu.2
  have e2 : b.toDrive.realDriver = dr a := by unfold dr Drive.realDriver; rw [hbW]
  rw [e1, e2, hbZ] at hcut
  have htip : a.zipChart T (pt 0) = pt (a.η T) := by
    rw [hg.tip, ← hbs, finish_segment hb.good ht0, hbη T le_rfl]
  obtain ⟨u1, u2, u3, u4⟩ := h.unzip ht
  refine ⟨hd, hcut, fun s x hx => hit_of h ht hx, ⟨hg.cont, hg.inj, fun _ hz => (hg.up hz).1, u2.congr fun z hz => ?_⟩, hg.inf, h.gen.1.1, fun x => N27_4Fin.zip_ne_pole hg (N27_4Fin.closure_half_im' (N7_3Fin.realPt_mem x)), htip, fun p hp he => ?_, hw, ho⟩
  · show value (a.zipChart T (pt z)) = _
    rw [u1 z hz]; rfl
  · have h1 : p ≠ pole := by
      rintro rfl
      rw [hg.inf] at he
      exact (OnePoint.coe_ne_infty _) he.symm
    obtain ⟨z, rfl⟩ : ∃ z : ℂ, p = pt z := ⟨value p, (N17_2Chart.pt_value h1).symm⟩
    have hz : z ∈ Hbar := N27_4Fin.closure_half_im' hp
    rw [← pt_zip hg hz] at he
    rw [tip_only h ht0 ht hz (OnePoint.coe_injective he)]

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl
