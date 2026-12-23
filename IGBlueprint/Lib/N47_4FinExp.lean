import IGBlueprint.Lib.N47_4FinAsm
import IGBlueprint.Lib.N47_2Fin

/-!
# Node 47.4: cuts before the split

`exists_exposed`: countably many candidates such that, almost surely, there are cuts with tips as near to the target as we like, which are taken before the
boundary chord separates its mark from the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (dom0 Whole.together Whole.zero_mem radial_facts split_facts realPt_front prefixStep exists_mark)
open IGBlueprint.Lib.N47_2FinTip (tipStep)

local notation "𝕀" => unitInterval

theorem avail_congr {U : Region} {v w : Sph} {a b : Curve} {s t : ℝ} (h : (a.part 0 s).trace = (b.part 0 t).trace) :
    availableTogether U v w a s ↔ availableTogether U v w b t := by
  unfold availableTogether; rw [h]

theorem trace_mono (r : Radial) {s t : ℝ≥0} (hst : s ≤ t) : r.trace s ⊆ r.trace t := image_mono (Icc_subset_Icc_right hst)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem exists_cuts' (h35 : Open35_3) (h42 : Open42_2) (hK : 4 < K) (hw : w.branching K) (hu : u ∈ H) :
    ∃ B : Set Candidate, B.Countable ∧ (∀ d ∈ B, d.valid K w) ∧ ∀ᵐ g ∂w.field K, let r := radialTarget K w u g
      ∀ s t, s < t → r.beforeFusion (w.circular K u) t → ∃ v ∈ Ioo s t, ∃ d ∈ B, Ahead d K w u g ∧ represents d K w u g v := by
  have hfr : ∀ q : ℚ, realPt q ∈ frontier half := fun q => realPt_front q
  have hne : ∀ q : {q : ℚ // q ≠ 0}, realPt (q.1 : ℝ) ≠ pt 0 := fun q h => q.2 (by
    have := OnePoint.coe_injective h
    exact_mod_cast this)
  choose B hBc hBv hBt using fun q : {q : ℚ // q ≠ 0} => tipStep h35 h42 K w u (realPt (q.1 : ℝ)) hK hw hu (hfr q.1) (hne q)
  refine ⟨⋃ q, B q, countable_iUnion hBc, ?_, ?_⟩
  · intro d hd
    obtain ⟨q, hq⟩ := mem_iUnion.1 hd
    exact (hBv q d hq).2
  · filter_upwards [radial_facts h35 N47_2Fin.fuseStep N47_2Fin.spanStep hK hw hu, ae_all_iff.2 hBt,
      ae_all_iff.2 fun q : {q : ℚ // q ≠ 0} => split_facts h35 N47_2Fin.fuseStep N47_2Fin.spanStep hK hw hu (hfr q.1)] with g h1 h2 h3
    intro r s t hst hb
    have h := h1.1
    have hun := h1.2.2 t hb
    have hcis : Continuous cis := by unfold cis; fun_prop
    have hf : ContinuousOn (r.inv t ∘ cis) (r.spanAt (w.circular K u) t) :=
      (h.gen t).1.comp hcis.continuousOn fun x _ => N47_2Fin.cis_mem x
    obtain ⟨q, hq, x, hx, he⟩ := exists_mark hu isOpen_Ioo hun.1 hf hun.2.2.1 fun x hx => (hun.2.2.2 x hx).1.1
    set y : ℂ := r.inv t (cis x) with ey
    have hyt : y ∈ circle \ r.trace t := (hun.2.2.2 x hx).1
    have hyc : y ∈ closure (dom0 r t) := h.inv_mem_closure t (N47_2Fin.cis_mem x)
    have hc := h3 ⟨q, hq⟩
    have he' : roundIn u (realPt q) = pt y := he
    have hc' := hc
    rw [he', N47_2Fin.roundIn_self hu] at hc'
    obtain ⟨τ, hτ, h5⟩ := h.prefix_split t hyt hyc hc'
    obtain ⟨σ, hσ, h6⟩ := prefixStep r _ τ s t h hτ h5 hst
    obtain ⟨d, hd, hav, hft⟩ := h2 ⟨q, hq⟩ σ τ hσ.1 hσ.2 hτ.2
    obtain ⟨v, hv, h7⟩ := h6 _ hft
    have hcut : r.arc v = cut d K w u g := h7.trans (by
      show _ = ((targetBranch K w d.e g).map (roundIn u)).part 0 (((targetBranch K w d.e g).map (roundIn u)).firstTime {d.tip K w u g})
      rw [(hBv _ d hd).1])
    refine ⟨v, hv, d, mem_iUnion.2 ⟨_, hd⟩, ?_, hav, hcut⟩
    obtain ⟨ρ, -, e⟩ := h.arc_path v
    have hsub := trace_mono r hv.2.le
    have h8 := h.together v ⟨hyt.1, fun h9 => hyt.2 (hsub h9)⟩
      (closure_mono (connectedComponentIn_mono _ (sdiff_subset_sdiff_right hsub)) hyc) e
    show availableTogether disc (roundIn u d.e) (pt 0) (cut d K w u g) 1
    rw [(hBv _ d hd).1, he']
    refine (avail_congr ?_).1 h8
    rw [← e, hcut, N47_3Fin.trace_part _ le_rfl zero_le_one le_rfl]; rfl

/-- **Cuts before the split with late tips.** -/
theorem exists_exposed (h35 : Open35_3) (h42 : Open42_2) (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H) :
    ∃ E : Set Candidate, E.Countable ∧ (∀ d ∈ E, d.valid K w) ∧ ∀ᵐ g ∂w.field K, ∀ V ∈ 𝓝 (pt 0), ∃ d ∈ E, d.available K w g ∧ Ahead d K w u g ∧
      d.tip K w u g ∈ V := by
  have hK4 : 4 < K := by linarith
  obtain ⟨E, hE, hEv, hcut⟩ := exists_cuts' h35 h42 hK4 hw hu
  refine ⟨E, hE, hEv, ?_⟩
  have h4 : ∀ᵐ g ∂w.field K, ∀ d ∈ E, d.available K w g → N47_2Fin.Slit (d.slit K w g) (d.walks K w g) :=
    (ae_ball_iff hE).2 fun d hd => N47_2Fin.slitStep K w d hK4 hw (hEv d hd)
  have h5 : ∀ᵐ g ∂w.field K, ∀ d ∈ E, d.available K w g → comparison d K w u g ∧ (cut d K w u g).start = pt (cis (2*u.arg)) :=
    (ae_ball_iff hE).2 fun d hd => N47_2Fin.word_facts h42 N47_2Fin.slitStep N47_2Fin.walkStep N47_2Fin.fillStep N47_2Fin.bandStep N47_2Fin.placeStep
      hK4 hw hu (hEv d hd)
  filter_upwards [hcut, h4, h5, radial_facts h35 N47_2Fin.fuseStep N47_2Fin.spanStep hK4 hw hu] with g a2 a4 a5 a6 V hV
  obtain ⟨v, -, d, hd, hr, ht, -⟩ := exists_late (B := {d | d ∈ E ∧ Ahead d K w u g}) a6.1 rfl (a6.2.1 hK)
    (fun s t hst hb => by obtain ⟨v, hv, d, hd, h1, h2⟩ := a2 s t hst hb; exact ⟨v, hv, d, ⟨hd, h1⟩, h2⟩)
    (fun d hd ha => N47_3Fin.cut_finish hu (hEv d hd.1) (a4 d hd.1 ha) (a5 d hd.1 ha).1) hV 0
  exact ⟨d, hd.1, hr.1, hd.2, ht⟩

end IGBlueprint.Lib.N47_4Fin
