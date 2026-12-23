import IGBlueprint.Lib.N48_4FinRea
import IGBlueprint.Lib.N48_1Fin
import IGBlueprint.Lib.N34_5FinAsmC

/-!
# Node 48.4: almost every realization

`rlz_ae`: from 34.4 and 34.5, almost every field gives a realization `Rlz` at the origin, and the disks of the past are the lenses between the
two walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls wls_eq sheet_pos Open34_4 Geo Sites srv_iff cen oi_good)
open IGBlueprint.Lib.N36_2Fin (flw per dd Two Open34_5 Lev contour_area eta_iff)
open IGBlueprint.Lib.N29_5Fin (Below)

variable {k : ℝ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {e : Inward} {u : ℂ}

/-- The level structure of the inward chain. -/
theorem lev_of (hS : Sites q u) (G : Geo k q L R c) (C : e.fromContour u c) : Lev c u e := by
  obtain ⟨hI, hη, ⟨-, hm, -, -, hc, hmo, ho, hd⟩, ho', -, hN, hfl⟩ := C
  obtain ⟨m, hm'⟩ := hS.mem
  refine ⟨contour_area G, fun t => by rw [← hm']; exact eta_iff G m t, hI ▸ hc, hI ▸ hmo, fun s => ?_, fun t ht z => ?_, hN, ho', hfl⟩
  · obtain ⟨t, ht, h⟩ := (ho ▸ mem_univ s : s ∈ e.A '' e.I)
    rw [hI] at ht
    exact ⟨t, ht, h⟩
  · have htI : t ∈ e.I := hI ▸ ht
    have h1 := (hd t htI).2
    have h2 : e.η '' Iic t = cen c u '' Iic t := image_congr fun r hr => hη r (hm t htI hr)
    rw [h2] at h1
    show z - u ∈ e.survivor t ↔ _
    rw [h1]
    have h3 := srv_iff c u t (z - u)
    rw [sub_add_cancel] at h3
    exact h3

/-- **The inverted ray** is generated and transient. -/
theorem ray_facts (hk : flowing k) {X : PlaneField → PlaneRay} {G : PlaneField → PlanePair (ordinaryInversion k)}
    (hX : HasLawOn (plaw (sd k)) (fun g => (X g, (G g).2)) (entrance (ordinaryInversion k))) :
    ∀ᵐ g ∂plaw (sd k), (X g).generated ∧ N29_1.TipProps (X g) := by
  have hp := oi_good hk
  have hQ : ∀ᵐ e ∂(ordinaryInversion k).rayLaw, e.generated ∧ N29_1.TipProps e := by
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1, (n20_1 (ordinaryInversion k).q (ordinaryInversion k).ρ (ordinaryInversion k).μ hp.1 hp.2).2]
      with e he ht
    exact ⟨he.1, N24_5.continuous_η_of_generated he.1, (he.1 0).1, N24_5.tendsto_cobounded_of_pt ht⟩
  rw [← N24_5.Closed.map_fst_entrance hp] at hQ
  have := ae_of_ae_map measurable_fst.aemeasurable hQ
  rw [← hX.2] at this
  exact ae_of_ae_map hX.1 this

/-- **Almost every realization.** -/
theorem rlz_ae {K : ℝ} (h4 : Open34_4) (h5 : Open34_5) (hK : narrow K) {L R : PlaneField → Ray} (hT : Two (dual K) 0 L R) :
    ∃ (e : PlaneField → Inward) (X : PlaneField → PlaneRay),
      HasLawOn (plaw (sd (dual K))) (fun g => (X g, invertedField (ordinaryInversion (dual K))
        (reduceField (ordinaryInversion (dual K)).r (moveField ⊤ 0 0 g)))) (entrance (ordinaryInversion (dual K))) ∧
      Recovers (plaw (sd (dual K))) (fun g => reduceField (ordinaryInversion (dual K)).r (moveField ⊤ 0 0 g)) X ∧
      ∀ᵐ g ∂plaw (sd (dual K)), (ctr (dual K) g).onDisks (dual K) (wls (L g) (R g)) 0 .left ∧
        ∀ A P : Passage, incidentPair (dual K) (wls (L g) (R g)) .left = (A, P) → Below A.pos P.pos → Below P.pos (deck 1 ∘ A.pos) →
          InjOn Complex.exp (A.gapRegion P) → ∃ E E' D, Rlz (dual K) E E' D (ctr (dual K) g) A P (e g) (X g) := by
  have hk := flw hK.1
  have h2 := N48_1Fin.dual_wide hK
  obtain ⟨q, L', R', i, hq, hT', hi, hL, hR⟩ := N36_2Fin.exists_list hk hT
  obtain ⟨-, h6⟩ := h5 (dual K) (plaw (sd (dual K))) q (fun _ => 0) id L' R' hk (isProb_plaw (good hk)) (fun i => (hT' i).1) fun i => (hT' i).2
  obtain ⟨e, X, h7, h8, -, h9, -⟩ := h6 0
  refine ⟨e, X, h7, h8, ?_⟩
  filter_upwards [N48_1Fin.geo4 h4 hk h2 hq hT', h9, ray_facts hk (G := fun g => (X g, _)) h7] with g G ⟨_, a1, a2, _⟩ ⟨a3, a4⟩
  have hd := G.many h2 i .left
  rw [hi, hL, hR] at hd
  refine ⟨hd, fun A P hAP hle hne hin => ?_⟩
  have hlev := lev_of hq G a1
  obtain ⟨E, E', W, F, hE, hE'⟩ := G.world
  have h0 : (0:ℂ) ∈ range q := hq.mem
  obtain ⟨a, ha⟩ := hE i
  obtain ⟨b, hb⟩ := hE' i
  rw [hi, hL] at ha
  rw [hi, hR] at hb
  have nE := W.nL 0 h0
  have nE' := W.nR 0 h0
  have hw : wls (L g) (R g) = ((E 0).sequence, ((E' 0).addIndex (b - a)).sequence) := by rw [ha, hb, wls_eq nE]
  rw [hw] at hAP
  have hA : A = sheets (sd (dual K)) (π / 2) (E 0).sequence 0 := (congrArg Prod.fst hAP).symm
  have hP : P = sheets (sd (dual K)) (-π / 2) ((E' 0).addIndex (b - a)).sequence 1 := (congrArg Prod.snd hAP).symm
  refine ⟨E, E', range q, W, N32_1Fin.dense_dy.mono hq.dy, F, h0, ?_, ⟨b - a + 1, ?_⟩, hle, hne, hin, hlev, a1.1, fun t ht => ?_, a2.2, ?_, a3, a4⟩
  · have := sheet_pos nE (sd (dual K)) (π / 2) 0 0
    rw [N26_1Fin.addIndex_zero, add_zero] at this
    rw [hA]; exact this
  · rw [hP]; exact sheet_pos nE' _ _ _ _
  · rw [a1.2.1 t ht, sub_zero]; rfl
  · exact fun t U hU a b x y ha hb h1 h2 h3 => N36_2Fin.uni hq G hU ha hb h1 h2 h3

end IGBlueprint.Lib.N48_4Fin
