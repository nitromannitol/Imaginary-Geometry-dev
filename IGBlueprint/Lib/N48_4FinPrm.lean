import IGBlueprint.Lib.N48_4FinDor
import IGBlueprint.Lib.N48_4FinSeq
import IGBlueprint.Lib.N48_4FinMdl
import IGBlueprint.Lib.N48_4FinClk

/-!
# Node 48.4: one realization

`Rlz`: the contour, the two walls of its past at the origin, the inward chain and the inverted ray. `Rlz.pre`: with the chords of the lenses,
the inverted ray in the logarithmic plane has the lens structure `Pre`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N36_2Fin (vis Lev rm)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {D : Set ℂ} {c : Contour} {A P : Passage} {i : Inward} {x : PlaneRay}

/-- The order of the walls gives the relative index of the two rays. -/
theorem alt_of_below {a b : PlaneRay} (ha : Nice a) (hb : Nice b) {j : ℤ} (h1 : Below (line a 0) (line b j))
    (h2 : Below (line b j) (deck 1 ∘ line a 0)) : Alt a b (1 - j) := by
  have e1 : deck 1 ∘ line a 0 = line a 1 := by funext t; exact (line_add a 0 1 t).symm
  have e2 : deck 1 ∘ line b j = line b (j + 1) := by funext t; exact (line_add b j 1 t).symm
  rw [e1] at h2
  have h3 := N29_9Fin.below_shift (properLine ha 0) (properLine hb j) h1 1
  rw [e1, e2] at h3
  refine alt_of_between ha hb ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨(mem_closure_upSet (properLine hb j)).2 (h2.up (properLine ha 1) t),
    (mem_closure_downSet (properLine hb (j + 1))).2 (h3.down (properLine ha 1) t)⟩

/-- **One realization**: the contour, the walls at the origin, the inward chain and its ray. -/
structure Rlz (k : ℝ) (e e' : ℂ → PlaneRay) (D : Set ℂ) (c : Contour) (A P : Passage) (i : Inward) (x : PlaneRay) : Prop where
  W : World k e e' D
  dy : Dense D
  F : Full e e' D c c.through
  hv : (0:ℂ) ∈ D
  hA : A.pos = line (e 0) 0
  hP : ∃ j, P.pos = line (e' 0) j
  le : Below A.pos P.pos
  next : Below P.pos (deck 1 ∘ A.pos)
  inj : InjOn Complex.exp (A.gapRegion P)
  lev : Lev c 0 i
  dom : i.I = Iio (c.through 0)
  eta : ∀ t ∈ i.I, i.η t = c.η t
  proj : ∀ t, i.increasingAt t → invert (pt (i.η t)) = pt (x.η (i.A t))
  conv : Blk.Conv c
  gen : x.generated
  tp : TipProps x

namespace Rlz

variable (H : Rlz k e e' D c A P i x)
include H

theorem alt : ∃ d, Alt (e 0) (e' 0) d ∧ P.pos = line (e' 0) (0 + 1 - d) := by
  obtain ⟨j, hj⟩ := H.hP
  have h1 := H.le
  have h2 := H.next
  rw [H.hA, hj] at h1
  rw [H.hA, hj] at h2
  exact ⟨1 - j, alt_of_below (H.W.nL 0 H.hv) (H.W.nR 0 H.hv) h1 h2, by rw [hj]; congr 1; ring⟩

theorem str : Str A P := by
  obtain ⟨j, hj⟩ := H.hP
  have nL := H.W.nL 0 H.hv
  have nR := H.W.nR 0 H.hv
  refine ⟨H.hA ▸ properLine nL 0, hj ▸ properLine nR j, H.le, H.next, ?_, ?_⟩
  · rw [H.hA, hj]
    exact fun u v huv h => H.W.sw.noRun H.hv H.hv _ (properLine nL 0).cont (prj_line nL 0 0) j u v huv h
  · rw [H.hA, hj]
    exact fun u v huv h => H.W.noRun H.hv H.hv _ (properLine nR j).cont (prj_line nR j 0) 0 u v huv h

/-- Each level has a time at which the ray is read. -/
theorem read (s : ℝ) : ∃ t < c.through 0, i.A t = s ∧ invert (pt (c.η t)) = pt (x.η s) := by
  set T := c.through 0 with hT
  obtain ⟨t₁, h1, e1⟩ := H.lev.onto s
  obtain ⟨t₀, h0, e0⟩ := H.lev.onto (s - 1)
  have hcont : ContinuousOn i.A (Icc t₀ t₁) := H.lev.cont.mono fun t ht => ht.2.trans_lt h1
  have h01 : t₀ ≤ t₁ := by
    by_contra hn
    have := H.lev.mono (mem_Iio.2 h1) (mem_Iio.2 h0) (not_le.1 hn).le
    rw [e0, e1] at this; linarith
  set K : Set ℝ := Icc t₀ t₁ ∩ i.A ⁻¹' {s} with hK
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, hmin⟩ := hKc.exists_isLeast ⟨t₁, ⟨h01, le_rfl⟩, e1⟩
  have htT : t < T := ht.1.2.trans_lt h1
  have hA : i.A t = s := ht.2
  have hinc : i.increasingAt t := by
    refine ⟨H.dom ▸ htT, ?_⟩
    rintro ⟨u, hu, v, hv, hut, htv, h⟩
    rw [H.dom] at hu hv
    have h2 : i.A u = s := le_antisymm (hA ▸ H.lev.mono hu (mem_Iio.2 htT) hut.le) (by
      rw [h, ← hA]; exact H.lev.mono (mem_Iio.2 htT) hv htv.le)
    have h3 : t₀ ≤ u := by
      by_contra hn
      have := H.lev.mono hu (mem_Iio.2 h0) (not_le.1 hn).le
      rw [e0, h2] at this; linarith
    exact absurd (hmin ⟨⟨h3, hut.le.trans ht.1.2⟩, h2⟩) (not_le.2 hut)
  refine ⟨t, htT, hA, ?_⟩
  rw [← H.eta t (H.dom ▸ htT), H.proj t hinc, hA]

theorem ne (s : ℝ) : x.η s ≠ 0 := fun h => by
  obtain ⟨t, -, -, h1⟩ := H.read s
  rw [h] at h1
  by_cases h2 : c.η t = 0
  · have h3 : invert (pt (c.η t)) = pole := by
      show (if c.η t = 0 then pole else pt (c.η t)⁻¹) = _
      rw [ite_eq_left h2]
    rw [h3] at h1
    exact OnePoint.infty_ne_coe _ h1
  · have h3 : invert (pt (c.η t)) = pt (c.η t)⁻¹ := by
      show (if c.η t = 0 then pole else pt (c.η t)⁻¹) = _
      rw [ite_eq_right h2]
    rw [h3] at h1
    exact inv_ne_zero h2 (OnePoint.coe_injective h1)

theorem exp_tip (s : ℝ) : Complex.exp (x.tipLog s) = x.η s := exp_tipLog ((H.gen s).2.2.2 s le_rfl).2.1 (H.ne s)

theorem lift_cont : Continuous x.tipLog := continuous_tipLog H.gen H.ne

theorem re_tip : Complex.re ∘ x.tipLog = fun t => Real.log ‖x.η t‖ := by
  funext t
  rw [← H.exp_tip t, Complex.norm_exp, Real.log_exp]; rfl

theorem lift_bot : Tendsto (Complex.re ∘ x.tipLog) atBot atBot := by
  rw [H.re_tip]
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => norm_pos_iff.2 (H.ne t)⟩)
  have := H.tp.zero.norm
  rwa [norm_zero] at this

theorem lift_top : Tendsto (Complex.re ∘ x.tipLog) atTop atTop := by
  rw [H.re_tip]
  exact Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.comp H.tp.infty)

end Rlz

end IGBlueprint.Lib.N48_4Fin
