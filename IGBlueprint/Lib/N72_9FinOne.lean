import IGBlueprint.S72Cone
import IGBlueprint.Lib.N72_9FinOrd
import IGBlueprint.Lib.N72_9FinGrm

/-!
# Node 72.9: the first half

`off_ae`: for a profile whose source has an angular period above `2π`, the source ray of angle `-π/2` is not in the projected band arbitrarily near
the source. `firstHalf`: the first statement of 72.9, from 72.1.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N40_3Fin (wl sigma_facts)
open IGBlueprint.Lib.N40_4Fin (ae_fine_origin)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N71_4Fin (Mid)

variable {p : ConeProfile}

theorem rim_disjoint {Z : BankPair} {X : Curve} (h : p.occupied Z X) : ∀ C ∈ Z.disks, Disjoint C.U Z.rim := fun C hC =>
  Set.disjoint_left.2 fun x hx hr => by
    obtain ⟨z, hz, e⟩ := h.2.2.2.1 C hC
    have h1 : coverDisk Complex.I x ∈ coverDisk Complex.I '' C.U := mem_image_of_mem _ hx
    rw [e] at h1
    exact (connectedComponentIn_subset _ _ h1).2 (mem_image_of_mem _ hr)

/-- **The ray of the other sector is not in the band.** -/
theorem off_ae (h72 : type_of% @IGBlueprint.n72_1) (hp : p.good) (hr : p.a₀ ≤ p.r) (hσ2 : 2*π < p.sourceSeed.r / p.sourceSeed.σ) :
    ∀ᵐ x ∂p.markedLaw, let L := p.sourceLine (-(π/2)) x
      ∀ ε > 0, ∃ t ∈ L.I, ‖Complex.exp (L.pos t)‖ < ε ∧ pt (Complex.exp (L.pos t)) ∉ coneProjection '' (p.banks x).closed := by
  have hs := src_sector hp hr
  set q := p.sourceSeed with hq
  have hk := sector_q_lt hs
  have hg := hs.2.2.1
  obtain ⟨hσ, -⟩ := sigma_facts hs
  have hc : -2 < p.c := (Src.r_pos_iff hp.1).1 (Src.r_pos_of_a₀ hp.1 hr)
  have hπ := Real.pi_pos
  have hd := N26_4Fin.disk_data
  have hm : properData dWin p.sourceMean := ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, Src.source_harmonic p⟩
  have hP : IsProbabilityMeasure (gffLaw dWin p.sourceMean) := N25_2.isProbabilityMeasure_gffLaw hm.1.2 (N24_3Fin.harm_loc hm.2.2.2.2)
  let θ : Fin 3 → ℝ := ![π/2, π/2 + π, -(π/2)]
  have hpl : ∀ᵐ g ∂N28_4Fin.plaw q, (ProperLine (wl q (π/2) g) ∧ Below (wl q (π/2) g) (wl q (3*π/2) g) ∧
      Mid (wl q (3*π/2) g) (deck 1 ∘ wl q (-(π/2)) g) (deck 1 ∘ wl q (π/2) g)) ∧
      ∀ (n : ℕ) (i : Fin 3) t, Complex.exp (wl q (θ i) g t) ≠ fixedPt n := by
    refine (Pln.to_plaw hg (ae_plane_order hs (by linarith) (by linarith))).and
      (ae_all_iff.2 fun n => ae_all_iff.2 fun i => Pln.ae_miss hg hk (θ i) (ae_fine_origin hs _) (Complex.exp_ne_zero _))
  have key := Pln.ae_common (P := gffLaw dWin p.sourceMean) (h := id) (γ := fun φ i => p.sourceRay (θ i) φ) hg hk
    (fun i => ae_fine_origin hs (θ i)) hm ⟨aemeasurable_id, Measure.map_id⟩ (fun i => (Src.sourceVersion_of_a₀ hp hr (θ i)).2) hσ.ne' hpl
  have hmn : AEMeasurable (fun x : DiskPair => -x.2) p.markedLaw :=
    ((N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg : Measurable fun T : DiskField => -T).comp measurable_snd).aemeasurable
  rw [← neg_field hp hc] at key
  filter_upwards [(h72 p hp hr).2.1 (fun _ _ => univ) (fun _ _ _ _ _ => ae_of_all _ fun _ => mem_univ _), ae_of_ae_map hmn key]
    with x ⟨⟨hli, hfi, hocc⟩, hger, _⟩ ⟨g, N, ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
  intro L ε hε
  -- the lines on the common sheet
  have h53 : (3*π/2 : ℝ) = π/2 + π := by ring
  rw [h53] at h2 h3
  have hR := N29_2.properLine_deck h1 N
  have hRL := below_deck h1 h3.lo N h2
  have hM := mid_deck N h3
  have hcomm : (deck N ∘ (deck 1 ∘ wl q (π/2) g)) = deck 1 ∘ (deck N ∘ wl q (π/2) g) := by
    funext t; show deck N (deck 1 _) = deck 1 (deck N _); rw [deck_add, deck_add, add_comm]
  rw [hcomm] at hM
  have hpos : ∀ i, ∃ T, (∀ t ≤ T, t ∈ (p.sourceLine (θ i) x).I) ∧ ∀ t ≤ T, (p.sourceLine (θ i) x).pos t = deck N (wl q (θ i) g t) := fun i => by
    obtain ⟨hf, T, hT, h6⟩ := h5 i
    exact ⟨T, fun t ht => N28_2Fin.low_alive hT ht, fun t ht => (N29_7Fin.deck_zero' _).trans (h6 t ht)⟩
  have hexp : ∀ i (n : ℕ) t, Complex.exp ((deck N ∘ wl q (θ i) g) t) ≠ fixedPt n := fun i n t => by
    show Complex.exp (deck N _) ≠ _
    rw [N29_1.exp_deck]; exact h4 n i t
  have hrun : ∀ (s : Side) (i : Fin 3), s.θ + π = θ i → ∃ S, ∀ t ≤ S, kp ((deck N ∘ wl q (θ i) g) t) ∈ (p.banks x s).trace := fun s i e => by
    have hge := hger s
    rw [e] at hge
    obtain ⟨T, -, h6⟩ := hpos i
    exact germ_run ((h5 i).1.logArc 0) h6 (hexp i) hge
  obtain ⟨S0, hS0⟩ := hrun .right 0 (by show -(1:ℝ)*π/2 + π = π/2; ring)
  obtain ⟨S1, hS1⟩ := hrun .left 1 (by show -(-1:ℝ)*π/2 + π = π/2 + π; ring)
  obtain ⟨T, hTI, hT⟩ := hpos 2
  obtain ⟨B, hB⟩ := re_low hM.mid T
  obtain ⟨t, ht1, ht2⟩ := exists_off hocc.1 (rim_disjoint hocc) hli.2.1 hfi hR hRL hM (S := min S0 S1)
    (fun t ht => hS1 t (ht.trans (min_le_right _ _))) (fun t ht => hS0 t (ht.trans (min_le_left _ _))) (min B (Real.log ε))
  have htT : t ≤ T := by
    by_contra h
    exact absurd (hB t (not_le.1 h).le) (not_le.2 (ht1.trans_le (min_le_left _ _)))
  have hL : L.pos t = deck N (wl q (-(π/2)) g t) := hT t htT
  have he : Complex.exp (L.pos t) = Complex.exp ((deck N ∘ (deck 1 ∘ wl q (-(π/2)) g)) t) := by
    rw [hL]; show _ = Complex.exp (deck N (deck 1 _)); rw [N29_1.exp_deck, N29_1.exp_deck, N29_1.exp_deck]
  refine ⟨t, hTI t htT, ?_, by rw [he]; exact ht2⟩
  rw [he, Complex.norm_exp]
  exact (Real.exp_lt_exp.2 (ht1.trans_le (min_le_right _ _))).trans_eq (Real.exp_log hε)

theorem period_pos : 0 < period (dual 8) := by
  have h : 0 < chi (dual 8) := N28_4Fin.chi_pos' (Src.dual_pos (by norm_num))
  unfold period; positivity

/-- **The first half of 72.9.** -/
theorem firstHalf (h72 : type_of% @IGBlueprint.n72_1) : ∀ᵐ x ∂upperConeExample.markedLaw,
    let p := upperConeExample
    let L := p.sourceLine (-(π/2)) x
    ∀ ε > 0, ∃ t ∈ L.I, ‖Complex.exp (L.pos t)‖ < ε ∧ pt (Complex.exp (L.pos t)) ∉ coneProjection '' (p.banks x).closed := by
  have h0 := period_pos
  have hp : upperConeExample.good := ex_good (r := 2*period (dual 8)) (by linarith)
  refine off_ae h72 hp (show period (dual 8)/2 ≤ 2*period (dual 8) by linarith) ?_
  have h : 0 < upperConeExample.sourceSeed.σ := N28_4Fin.chi_pos' (Src.dual_pos (K := 8) (by norm_num))
  rw [src_r hp, lt_div_iff₀ h]
  show 2*π*chi (dual 8) < 2*period (dual 8)
  unfold period at h0 ⊢
  linarith

end IGBlueprint.Lib.N72_9Fin.Cut
