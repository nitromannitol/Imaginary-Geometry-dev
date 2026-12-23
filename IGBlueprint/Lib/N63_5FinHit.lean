import IGBlueprint.Lib.N63_5FinBar
import IGBlueprint.Lib.N63_1FinAsm
import IGBlueprint.Lib.N63_1FinSit

/-!
# Node 63.5: the first stop is the attachment

`hit_of`: for a clean host with the facts of 63.1, the first visit of the stop set by the bank of a side is at the lift of the switch, so the stopped arm
is the part of the ray from the second label up to the attachment. `hitStep`: the step `HitStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj)
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N60_4Fin (join_split map_comp map_congr)
open IGBlueprint.Lib.N28_4Fin (sd plaw)
open IGBlueprint.Lib.N50_2Fin (lst)
open IGBlueprint.Lib.N56_9Fin (Ban ban_of arm_eq stopSet zero_nmem)

variable {d : Host} {s : Side} {F : Sph → ℂ} {ρ : ℝ → ℝ} {T e : ℝ}

/-- The final arc is a curve of the closed half-plane from the switch to infinity. -/
theorem final_cl (hr : N63_1Fin.restarts d s) : (finalArc d s).trace ⊆ closure half := by
  obtain ⟨-, -, h3⟩ := hr
  by_cases ha : N63_1Fin.active d s
  · exact (h3 ha).2.2.2.2.2.1
  · have : finalArc d s = Curve.const pole := ite_eq_right ha
    rw [this, DefectA06.trace_const]
    rintro _ rfl; exact N17_2Chart.pole_mem

/-- The stopping law gives a time in the stop set. -/
theorem law_time {K : ℝ} {w : Word} {u : ℂ} {g : HField} (hl : stoppingLaw K w u g) (s : Side) :
    (∃ t ∈ Ioo (0 : ℝ) 1, (geometricBanks K w u g s).run t ∈ stopSet w s.opp (s.select 0 (-1)) u) ∧
      (stoppedArm K w u g s).finish = (matchingAccess K w u g s).vertex := by
  obtain ⟨⟨hm, hsh, t, ht, hv, hlap, -⟩, -, -⟩ := hl s
  refine ⟨⟨t, ht, ?_, ?_⟩, ?_⟩
  · rw [← hv, hm.2.2.2.1]; exact ⟨_, ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩, rfl⟩
  · rw [← hsh]; exact hlap
  · show ((stoppedBank K w u g s).part 0 _).finish = _
    rw [N60_4Fin.part_finish]; exact hm.2.2.1

/-- The first visit of the stop set is at the switch. -/
theorem first_eq (h : Hs d) (hF : Lif d F) {Z : Curve} (P : Par d s F Z ρ T e) (R : Rd d s)
    (hx : ∃ t ∈ Ioo (0 : ℝ) 1, Z.run t ∈ stopSet .bare s.opp (s.select 0 (-1)) d.q) :
    Z.firstTime (stopSet .bare s.opp (s.select 0 (-1)) d.q) = T := by
  obtain ⟨t, ht, hst⟩ := hx
  have hTt : T ≤ t := not_lt.1 fun h1 => no_early h hF P R ⟨ht.1, h1⟩ hst
  have T1 : T < 1 := hTt.trans_lt ht.2
  have mT : T ∈ Ioc (0 : ℝ) 1 := ⟨P.T0, P.T1⟩
  have hs : foot d s ≠ pole := fun h0 => by
    have h1 := P.top
    rw [h0, hF.inf, ← lg_pole, ← show Z.run 1 = pole from P.finish] at h1
    exact T1.ne (P.lg_inj mT ⟨zero_lt_one, le_rfl⟩ h1)
  have hTs : Z.run T ∈ stopSet .bare s.opp (s.select 0 (-1)) d.q := by
    rw [← P.lg_run mT, P.top, Lif.eq_im (hF.foot_re h s)]
    exact stop_of h.S.q_mem (hF.foot_J h s) (hF.foot_line h hs)
  refine IsLeast.csInf_eq ⟨.inr ⟨⟨P.T0.le, P.T1⟩, hTs⟩, ?_⟩
  rintro r (rfl | ⟨hr, hrs⟩)
  · exact P.T1
  · by_contra h1
    push Not at h1
    rcases hr.1.eq_or_lt with h2 | h2
    · rw [← h2, show Z.run 0 = pt 0 from P.start] at hrs; exact zero_nmem h.S.q_mem hrs
    · exact no_early h hF P R ⟨h2, h1⟩ hrs

/-- **The first stop of one host.** -/
theorem hit_of (h : Hs d) (h2 : N63_1Fin.twoShores d s) (R : Rd d s) (St : Stp d.K d.q d.g) : Hit d s := by
  have hq := h.S.q_mem
  obtain ⟨⟨A, a1, a2, a3, a4, a5, a6⟩, -, hrs⟩ := h2
  obtain ⟨F, hF⟩ := exists_lif h
  set Z := geometricBanks d.K .bare d.q d.g s with hZ
  have hB : Ban d.q Z := ban_of St.shape hq s
  have hsh := St.shape.2.2.2.2
  have z1 : Z.Simple := (hsh.1.1.1 s).1
  have z4 : Z.trace ⊆ closure half := fun x hx => hsh.1.2.2.1 (.inr (by cases s; exacts [.inl hx, .inr hx]))
  have hC : ContinuousOn d.inC (closure half) := h.X.extC.2
  have e1 : actualArm d s = Z.map (Ch d) := by
    show (Z.map (coverOut d.q)).map d.outC = _
    have c1 : ContinuousOn (coverOut d.q) Z.trace := N17_2Rev.continuous_exchange.comp_continuousOn hB.cont
    have c2 : MapsTo (coverOut d.q) Z.trace (closure half) := fun x hx => N63_1Fin.exch_cl (cov_cl h (z4 hx))
    rw [map_comp c1 ((N63_1Fin.outC_cont h.X).mono (image_subset_iff.2 c2))]
    refine map_congr fun x _ => ?_
    show d.inC (exchange (exchange (coverIn d.q x))) = _
    rw [N63_1Fin.exch_exch]; rfl
  obtain ⟨ρ, T, e, P⟩ := exists_par h hF z1 hB.start hB.finish z4 hB.cont hrs.1 hrs.2.1 (final_cl hrs) a3 a2 a5 a4 (e1.symm.trans a6)
  obtain ⟨l1, l2⟩ := law_time St.law s
  have hT := first_eq h hF P R l1
  have hPt : (Z.part 0 T).trace ⊆ Z.trace := by
    rw [N60_4Fin.part_tr Z le_rfl P.T0.le P.T1]
    exact image_mono (Icc_subset_Icc_right P.T1)
  have e2 : (stoppedArm d.K .bare d.q d.g s).map d.inC = (Z.part 0 T).map (Ch d) := by
    rw [arm_eq hq hB St.law]
    show ((Z.part 0 (Z.firstTime _)).map (coverIn d.q)).map d.inC = _
    rw [hT]
    exact map_comp (hB.cont.mono hPt) (hC.mono (image_subset_iff.2 fun x hx => cov_cl h (z4 (hPt hx))))
  have mT : T ∈ Ioc (0 : ℝ) 1 := ⟨P.T0, P.T1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2, e1]; exact P.pre
  · rw [e2]; exact P.fin
  · rw [e2, P.img]; exact ⟨e, ⟨P.e0.le, P.e1.le⟩, rfl⟩
  · rw [← l2, arm_eq hq hB St.law]
    show ((Z.part 0 (Z.firstTime _)).map (coverIn d.q)).finish = _
    rw [hT, mfinish (hB.cont.mono hPt), N60_4Fin.part_finish, ← P.lg_run mT, P.top]
    exact hF.ovr _ (foot_cl d s)

/-- **The first stop is the attachment.** -/
theorem hitStep : HitStep := by
  intro I _ h63 hSt K z L R hK hR
  have h1 := (h63 (plaw (sd (dual K))) K (lst z L R) hK (N63_1Fin.law_lst hK hR)).2
  filter_upwards [h1, N50_2Fin.siteStep I K z L R hK hR, N63_1Fin.sitStep I K z L R hK hR, ray_ae I K z L R hK hR, hSt K z L R hK hR]
    with h a b c e f i j hc s
  obtain ⟨g1, g2⟩ := a i j hc
  have H : Hs (N50_2Fin.hst K z L R h i j) := ⟨hc, b i j hc, g1, c i j hc, fun e => ((g2 s).2.1 e).2.2.2.1⟩
  exact hit_of H (g2 s) (e i j hc s) (f i j hc)

end IGBlueprint.Lib.N63_5Fin
