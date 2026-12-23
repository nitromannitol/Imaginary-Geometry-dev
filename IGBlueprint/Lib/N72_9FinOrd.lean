import IGBlueprint.S72ThresholdData
import IGBlueprint.Lib.N72_9FinDet
import IGBlueprint.Lib.N72_9FinPln
import IGBlueprint.Lib.N72_9FinSrd
import IGBlueprint.Lib.N72_2FinWrd
import IGBlueprint.Lib.N72_10Fin
import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N31_1FinN2Ch
import IGBlueprint.Lib.N1_3M3

/-!
# Node 72.9: the source rays of the two examples

`ex_good`: a bare profile at eight is good. `src_sector`: the seed of the source rays is a sector. `neg_field`: minus the field of the marked law is
the field of the source rays. `ae_plane_order`: the order of the lines of the plane. `mid_deck`: the order on each sheet.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N40_3Fin (wl ae_order sigma_facts)
open IGBlueprint.Lib.N40_4Fin (wl_eq originRay_add below_of_downSet wall_off ae_origin_line ae_fine_origin)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N71_4Fin (Mid NoArc)

/-! ### Order on the sheets -/

theorem below_deck {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (N : ℤ) (h : Below f g) : Below (deck N ∘ f) (deck N ∘ g) := by
  have key : ∀ {k : ℝ → ℂ}, ProperLine k → ∀ z, (z ∈ upSet (deck N ∘ k) ↔ z - ((fullTurn * N : ℝ) : ℂ) * Complex.I ∈ upSet k) ∧
      (z ∈ downSet (deck N ∘ k) ↔ z - ((fullTurn * N : ℝ) : ℂ) * Complex.I ∈ downSet k) := fun hk z => by
    have h := N29_1.sides_translate hk (N29_2.properLine_deck hk N) (w := ((fullTurn * N : ℝ) : ℂ) * Complex.I) (by
      rw [range_comp]; exact image_congr fun z _ => deck_apply N z) (z - ((fullTurn * N : ℝ) : ℂ) * Complex.I)
    rwa [sub_add_cancel] at h
  exact ⟨fun z hz => (key hg z).2.2 (h.1 ((key hf z).2.1 hz)), fun z hz => (key hf z).1.2 (h.2 ((key hg z).1.1 hz))⟩

theorem noArc_deck {f x : ℝ → ℂ} (N : ℤ) (h : NoArc x f) : NoArc (deck N ∘ x) (deck N ∘ f) := fun u v huv hs => h u v huv (by
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨a, ha⟩ := hs ⟨t, ht, rfl⟩
  refine ⟨a, ?_⟩
  have h1 : deck N (f a) = deck N (x t) := ha
  rw [deck_apply, deck_apply] at h1
  exact add_right_cancel h1)

theorem mid_deck {f x g : ℝ → ℂ} (N : ℤ) (h : Mid f x g) : Mid (deck N ∘ f) (deck N ∘ x) (deck N ∘ g) :=
  ⟨N29_2.properLine_deck h.lo N, N29_2.properLine_deck h.mid N, N29_2.properLine_deck h.up N, below_deck h.lo h.mid N h.above,
    below_deck h.mid h.up N h.below, noArc_deck N h.offLo, noArc_deck N h.offUp⟩

/-! ### The order in the plane -/

variable {q : Seed} {K : ℝ}

theorem ae_next (hp : q.sector K) (θ : ℝ) : ∀ᵐ h ∂wpField q.r, wl q (θ + q.r / q.σ) h.rep = deck 1 ∘ wl q θ h.rep := by
  obtain ⟨hσ, -⟩ := sigma_facts hp
  filter_upwards [ae_origin_line hp θ, ae_fine_origin hp (θ + q.r / q.σ)] with h a1 a2
  rw [wl_eq a2, wl_eq a1.1, originRay_add hσ, (a1.2 1).1]
  funext t
  rw [N29_1.tipLog_addIndex]; simp [deck]

/-- **The lines of the angles `3π/2`, `θ` and `π/2` on the next sheet**, for `θ` in the complementary sector. -/
theorem ae_plane_order (hp : q.sector K) {θ : ℝ} (h1 : 3*π/2 < θ + q.r / q.σ) (h2 : θ < π/2) :
    ∀ᵐ x ∂wpField q.r, ProperLine (wl q (π/2) x.rep) ∧ Below (wl q (π/2) x.rep) (wl q (3*π/2) x.rep) ∧
      Mid (wl q (3*π/2) x.rep) (deck 1 ∘ wl q θ x.rep) (deck 1 ∘ wl q (π/2) x.rep) := by
  have hk := sector_q_lt hp
  have hg := hp.2.2.1
  obtain ⟨hσ, hr⟩ := sigma_facts hp
  have hrσ : π ≤ q.r / q.σ := (le_div_iff₀ hσ).2 hr
  have hπ := Real.pi_pos
  have d1 : θ + q.r / q.σ - 3*π/2 ∈ Ioo 0 (q.r / q.σ) := ⟨by linarith, by linarith⟩
  have d2 : (π/2 + q.r / q.σ) - (θ + q.r / q.σ) ∈ Ioo 0 (q.r / q.σ) := ⟨by linarith, by linarith⟩
  filter_upwards [ae_next hp θ, ae_next hp (π/2), ae_fine_origin hp (π/2 + q.r / q.σ), ae_fine_origin hp (3*π/2),
    ae_fine_origin hp (θ + q.r / q.σ), ae_order hg hk d1, ae_order hg hk d2, wall_off hg hk d1, wall_off hg hk d2,
    N40_4Fin.ae_two hp] with x e1 e2 a2 a3 a4 a5 a6 a7 a8 a9
  have l1 : ProperLine (wl q (3*π/2) x.rep) := wl_eq a3 ▸ a3.line
  have l2 : ProperLine (wl q (θ + q.r / q.σ) x.rep) := wl_eq a4 ▸ a4.line
  have l3 : ProperLine (wl q (π/2 + q.r / q.σ) x.rep) := wl_eq a2 ▸ a2.line
  refine ⟨a9.lo, a9.le, ?_⟩
  rw [← e1, ← e2]
  exact ⟨l1, l2, l3, below_of_downSet l1 l2 a5, below_of_downSet l2 l3 a6, a7.2, a8.1⟩

/-! ### The profiles -/

/-- The bare profile at eight. -/
def ex (r : ℝ) : ConeProfile := ⟨8, r, 0, .bare, π⟩

theorem ex_circular (r : ℝ) : (ex r).circular = .one 0 π (ex r).c := by
  have h : ∀ s, Word.bare.total s = 0 := fun s => by
    cases s <;> exact Fin.sum_univ_zero (fun i : Fin 0 => (([] : Marks).get i).2)
  show (⟨0, _⟩ : CircleWord) = ⟨0, _⟩
  congr 1
  show [] ++ [(π, (ex r).c - Word.bare.total .left - Word.bare.total .right, (0 : ℤ))] ++ [] = _
  rw [h, h, sub_zero, sub_zero]; rfl

theorem ex_good {r : ℝ} (hr : 0 < r) : (ex r).good := by
  have hπ := Real.pi_pos
  refine ⟨by show (4:ℝ) < 8; norm_num, hπ, by show π < 2 * π; linarith, ?_, fun s x hx => ?_, by rw [ex_circular]; exact N72_10Fin.one_ordered _,
    fun s t _ => ?_⟩
  · exact N1_3.ordered_bare
  · obtain ⟨b, hb⟩ := hx
    cases s <;> exact absurd hb (List.not_mem_nil)
  · have h0 : Word.bare.cum s t = 0 := by cases s <;> exact Fin.sum_univ_zero _
    show Word.bare.cum s t ∈ _
    rw [h0]
    have : 0 < r / lam 8 := div_pos hr (div_pos hπ (Real.sqrt_pos.2 (by norm_num)))
    exact ⟨by norm_num, by show 0 < r / lam 8 - 2 + 2; linarith⟩

variable {p : ConeProfile}

theorem src_r (hp : p.good) : p.sourceSeed.r = p.r := by
  have := Src.lam_dual_pos hp.1
  show (p.r / lam (dual p.K) - 2 + 2) * lam (dual p.K) = p.r
  field_simp; ring

theorem src_sector (hp : p.good) (hr : p.a₀ ≤ p.r) : p.sourceSeed.sector p.K :=
  ⟨hp.1, rfl, (Src.seed_good_iff hp.1).2 (Src.r_pos_of_a₀ hp.1 hr), by rw [src_r hp]; exact hr⟩

theorem mean_marked (p : ConeProfile) (K C : ℝ) (z : ℂ) : p.markedWord.harmonic K C z = p.circular.harmonic K C z := by
  have key : ∀ G : ℝ → ℝ → ℝ, (∀ x, G x 0 = 0) → ∑ i, G (p.markedWord.v i) (p.markedWord.ρ i) = ∑ i, G (p.circular.v i) (p.circular.ρ i) := fun G hG => by
    have h1 : ∀ a : CircleWord, ∑ i, G (a.v i) (a.ρ i) = (a.data.map fun d => G d.1 d.2.1).sum := fun a =>
      Fin.sum_univ_fun_getElem a.data (fun d => G d.1 d.2.1)
    rw [h1, h1]
    simp [ConeProfile.markedWord, hG]
  have h1 := key (fun x ρ => ρ * x) fun x => zero_mul _
  have h2 := key (fun x ρ => ρ / √K * (1 - z * cis (-x)).arg) fun x => by simp
  unfold CircleWord.harmonic
  rw [h1, h2]; rfl

/-- **Minus the field of the marked law is the field of the source rays.** -/
theorem neg_field (hp : p.good) (hc : -2 < p.c) : p.markedLaw.map (fun x => -x.2) = gffLaw dWin p.sourceMean := by
  have hL := (N35_2Fin.diskK_spec p.K (-p.b) p.C (by linarith [hp.1])).2 p.markedWord (N72_2Fin.marked_legal hp hc).1
  have h1 : p.markedLaw.map Prod.snd = gffLaw dWin (p.markedWord.harmonic p.K p.C) := hL.1.2
  have hcont : ContinuousOn (p.markedWord.harmonic p.K p.C) (points dWin) := by
    rw [N40_2Rep.points_dWin]; exact (N21_1.harmonic_harmonic _ p.K p.C).continuousOn
  have hm : Measurable fun T : DiskField => -T := N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg
  have h2 : p.markedLaw.map (fun x => -x.2) = (p.markedLaw.map Prod.snd).map fun T => -T :=
    (Measure.map_map hm measurable_snd).symm
  rw [h2, h1, N34_5FinDsk.neg_law N31_1Fin.dwin_adm hcont]
  exact congrArg _ (funext fun z => by rw [mean_marked]; rfl)

end IGBlueprint.Lib.N72_9Fin.Cut
