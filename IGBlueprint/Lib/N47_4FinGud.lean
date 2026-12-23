import IGBlueprint.Lib.N47_4FinTog
import IGBlueprint.Lib.N47_4FinCgs
import IGBlueprint.Lib.N47_4FinExp

/-!
# Node 47.4: good candidates

`Gut`: the facts at one field for a comparison family. `Good`: an available candidate whose mark is still joined with the target, read from its walks.
The cuts of good candidates are prefixes of the radial path (`Gut.pre`), so their cells increase (`Gut.nested`) and lie in the cells of the limit
(`Gut.sub`); good candidates with tips going to the target give a sequence of late bands (`Gut.lat`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (dom0 Whole.together Whole.zero_mem radial_facts split_facts)

local notation "𝕀" => unitInterval

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField} {Z : BankPair} {B : Set Candidate}

/-- The outward coordinate of the mark. -/
def mk (d : Candidate) : ℂ := value (exchange d.e)

theorem mk_eq (hu : u ∈ H) {d : Candidate} (h1 : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : toOut u (roundIn u d.e) = pt (mk d) := by
  show exchange (diskToHalf u (roundIn u d.e)) = _
  rw [(N47_2Fin.dth_roundIn hu (frontier_subset_closure h1)).2]
  refine (N17_2Chart.pt_value fun h => h0 ?_).symm
  rw [← N3_2.exchange_exchange d.e, h, N6_3.exchange_pole]

theorem mark_mem (hu : u ∈ H) {d : Candidate} (h1 : d.e ∈ frontier half) : roundIn u d.e ∈ closure disc ∧ roundIn u d.e ∉ disc := by
  refine ⟨(N47_2Fin.dth_roundIn hu (frontier_subset_closure h1)).1, fun h => ?_⟩
  obtain ⟨y, hy, e⟩ := (N47_2Fin.bijOn_roundIn hu).surjOn h
  have := N47_2Fin.injOn_roundIn hu (subset_closure hy) (frontier_subset_closure h1) e
  exact N47_2Fin.not_half h1 (this ▸ hy)

/-- **A good candidate.** -/
def Good (d : Candidate) (K : ℝ) (w : Word) (u : ℂ) (g : HField) : Prop := d.available K w g ∧ d.banks K w u g ∈ Jo u (mk d)

/-- **A cut before the split is a prefix of the radial path.** -/
theorem pre_of_ahead {r : Radial} {d : Candidate} {c : Curve} (hc : agreeToSplit disc (roundIn u d.e) (pt 0) c r.path) {τ : ℝ} (hτ : τ ∈ 𝕀)
    (h : availableTogether disc (roundIn u d.e) (pt 0) (c.part 0 τ) 1) : ∃ ρ ∈ 𝕀, c.part 0 τ = r.path.part 0 ρ := by
  set y := roundIn u d.e
  have hbd : ∀ b : Curve, BddAbove (insert 0 {t ∈ 𝕀 | availableTogether disc y (pt 0) b t}) := fun b =>
    ⟨1, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.2]⟩
  have hsup : ∀ b : Curve, sSup (insert 0 {t ∈ 𝕀 | availableTogether disc y (pt 0) b t}) ∈ 𝕀 := fun b =>
    ⟨le_csSup (hbd b) (mem_insert _ _), csSup_le (insert_nonempty _ _) (by rintro x (rfl | hx); exacts [zero_le_one, hx.1.2])⟩
  have h' : availableTogether disc y (pt 0) c τ := (avail_congr (by
    rw [N1_1.part_part _ hτ N16_1Fin.mem_I1, mul_one])).1 h
  have hle := le_csSup (hbd c) (.inr ⟨hτ, h'⟩)
  have hc' : c.part 0 _ = r.path.part 0 _ := hc
  set σ := sSup (insert 0 {t ∈ 𝕀 | availableTogether disc y (pt 0) c t})
  set σ' := sSup (insert 0 {t ∈ 𝕀 | availableTogether disc y (pt 0) r.path t})
  have hσ : σ ∈ 𝕀 := hsup c
  have hσ' : σ' ∈ 𝕀 := hsup r.path
  have hv : τ / σ ∈ 𝕀 := ⟨div_nonneg hτ.1 hσ.1, div_le_one_of_le₀ hle hσ.1⟩
  have hm : σ * (τ / σ) = τ := by
    rcases hσ.1.eq_or_lt with h0 | h0
    · have : τ = 0 := le_antisymm (hle.trans h0.symm.le) hτ.1
      rw [this, zero_div, mul_zero]
    · exact mul_div_cancel₀ _ h0.ne'
  refine ⟨σ' * (τ / σ), unitInterval.mul_mem hσ' hv, ?_⟩
  rw [← N1_1.part_part _ hσ' hv, ← hc', N1_1.part_part _ hσ hv, hm]

/-- **The facts at one field.** -/
structure Gut (K : ℝ) (w : Word) (u : ℂ) (Z : BankPair) (B : Set Candidate) (g : HField) : Prop where
  hK : 8 ≤ K
  whole : Whole (radialTarget K w u g)
  rnd : Rnd K u Z (radialPath K w u g) (pt 0)
  cnd : ∀ d ∈ B, d.available K w g → Cnd K w u d g
  pre : ∀ d ∈ B, Good d K w u g → ∃ ρ ∈ 𝕀, cut d K w u g = (radialPath K w u g).part 0 ρ
  join : ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, d.available K w g → d.tip K w u g ∈ N → ∀ s, Joined V (Z s) (d.banks K w u g s)
  late : ∀ V ∈ 𝓝 (pt 0), ∃ d ∈ B, Good d K w u g ∧ d.tip K w u g ∈ V

theorem gut_ae (hM : MeetStep) (h35 : Open35_3) (h42 : Open42_2) {Z : HField → BankPair} (S : Setup K w u Z B) :
    ∀ᵐ g ∂w.field K, Gut K w u (Z g) B g := by
  have hK4 : 4 < K := by have := S.hK; linarith
  have hu := S.hu
  have h1 : ∀ᵐ g ∂w.field K, ∀ d ∈ B, d.available K w g → Cnd K w u d g :=
    (ae_ball_iff S.cmp.1).2 fun d hd => cnd_ae hM h42 S.hK S.hw hu (S.cmp.2.1 d hd)
  have h2 : ∀ᵐ g ∂w.field K, ∀ d ∈ B, agreeToSplit disc (roundIn u d.e) (pt 0) ((targetBranch K w d.e g).map (roundIn u)) (radialTarget K w u g).path :=
    (ae_ball_iff S.cmp.1).2 fun d hd => (split_facts h35 N47_2Fin.fuseStep N47_2Fin.spanStep hK4 S.hw hu (S.cmp.2.1 d hd).1).mono fun g h => by
      rwa [N47_2Fin.roundIn_self hu] at h
  filter_upwards [h1, h2, S.ae, S.ahead, radial_facts h35 N47_2Fin.fuseStep N47_2Fin.spanStep hK4 S.hw hu] with g a1 a2 a3 a4 a5
  have iff : ∀ d ∈ B, d.available K w g → (d.banks K w u g ∈ Jo u (mk d) ↔ Ahead d K w u g) := fun d hd ha => by
    have hv := S.cmp.2.1 d hd
    have hm := mark_mem hu hv.1
    have hR := (a1 d hd ha).rnd
    exact hR.jo_iff (hR.band.2.2.2 S.hK) hm.1 hm.2 (mk_eq hu hv.1 hv.2.1)
  have hpre : ∀ d ∈ B, Good d K w u g → ∃ ρ ∈ 𝕀, cut d K w u g = (radialPath K w u g).part 0 ρ := fun d hd hG =>
    pre_of_ahead (a2 d hd) (N4_1.firstTime_mem _ _) ((iff d hd hG.1).1 hG.2)
  have hlate : ∀ V ∈ 𝓝 (pt 0), ∃ d ∈ B, Good d K w u g ∧ d.tip K w u g ∈ V := fun V hV => by
    obtain ⟨d, hd, b1, b2, b3⟩ := a4 V hV
    exact ⟨d, hd, ⟨b1, (iff d hd b1).2 b2⟩, b3⟩
  refine ⟨S.hK, a5.1, ⟨⟨a3.1, path_finish a5.1, ⟨0, by simp [IGBlueprint.D], rfl⟩, a3.2.1⟩, hu, ?_⟩, a1, hpre, a3.2.2, hlate⟩
  obtain ⟨d, hd, hG, -⟩ := hlate _ univ_mem
  obtain ⟨ρ, -, e⟩ := hpre d hd hG
  rw [← (a1 d hd hG.1).rnd.opening, e, N47_3Fin.run_part_zero]; rfl

namespace Gut

variable (G : Gut K w u Z B g)
include G

theorem closed_eq {d : Candidate} (hd : d ∈ B) (ha : d.available K w g) : (cut d K w u g).trace = (d.banks K w u g).closed :=
  (G.cnd d hd ha).rnd.band.2.2.2 G.hK

/-- The path of a good candidate lies in the radial path. -/
theorem sub_closed {d : Candidate} (hd : d ∈ B) (hG : Good d K w u g) : (d.banks K w u g).closed ⊆ Z.closed := by
  obtain ⟨ρ, hρ, e⟩ := G.pre d hd hG
  rw [← G.closed_eq hd hG.1, ← G.rnd.band.2.2.2 G.hK, e, N47_3Fin.trace_part _ le_rfl hρ.1 hρ.2]
  exact image_mono (Icc_subset_Icc_right hρ.2)

theorem sub {d : Candidate} (hd : d ∈ B) (hG : Good d K w u g) : Ot u (d.banks K w u g) ⊆ Ot u Z := fun _ hζ =>
  image_mono (G.rnd.toBnd.occ_sub (G.sub_closed hd hG)) hζ

/-- **The cells of good candidates are nested.** -/
theorem nested {d d' : Candidate} (hd : d ∈ B) (hd' : d' ∈ B) (hG : Good d K w u g) (hG' : Good d' K w u g) :
    Ot u (d.banks K w u g) ⊆ Ot u (d'.banks K w u g) ∨ Ot u (d'.banks K w u g) ⊆ Ot u (d.banks K w u g) := by
  have key : ∀ {a b : Candidate}, a ∈ B → b ∈ B → Good a K w u g → Good b K w u g → ∀ {ρ σ : ℝ}, ρ ∈ 𝕀 → σ ∈ 𝕀 → ρ ≤ σ →
      cut a K w u g = (radialPath K w u g).part 0 ρ → cut b K w u g = (radialPath K w u g).part 0 σ →
      Ot u (a.banks K w u g) ⊆ Ot u (b.banks K w u g) := by
    intro a b ha hb hGa hGb ρ σ hρ hσ hle e e' ζ hζ
    refine image_mono ((G.cnd b hb hGb.1).rnd.toBnd.occ_sub ?_) hζ
    rw [← G.closed_eq ha hGa.1, ← G.closed_eq hb hGb.1, e, e', N47_3Fin.trace_part _ le_rfl hρ.1 hρ.2, N47_3Fin.trace_part _ le_rfl hσ.1 hσ.2]
    exact image_mono (Icc_subset_Icc_right hle)
  obtain ⟨ρ, hρ, e⟩ := G.pre d hd hG
  obtain ⟨σ, hσ, e'⟩ := G.pre d' hd' hG'
  rcases le_total ρ σ with h | h
  exacts [Or.inl (key hd hd' hG hG' hρ hσ h e e'), Or.inr (key hd' hd hG' hG hσ hρ h e' e)]

/-- **Good candidates with tips going to the target give late bands.** -/
theorem lat {d : ℕ → Candidate} (hd : ∀ n, d n ∈ B) (hG : ∀ᶠ n in atTop, Good (d n) K w u g)
    (ht : Tendsto (fun n => (d n).tip K w u g) atTop (𝓝 (pt 0))) :
    ∃ n₀ V, Lat K w u Z (radialPath K w u g) (fun n => (d (n + n₀)).banks K w u g) (fun n => cut (d (n + n₀)) K w u g)
      (fun n => (d (n + n₀)).tip K w u g) V := by
  let V' : ℕ → Set Sph := fun k => pt '' Metric.ball (0 : ℂ) (1 / ((k : ℝ) + 1))
  have hV' : ∀ k, V' k ∈ 𝓝 (pt 0) := fun k =>
    OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  choose N hN hJ using fun k => G.join (V' k) (hV' k)
  obtain ⟨κ, hκ, hκ'⟩ := exists_rate (P := fun k n => (d n).tip K w u g ∈ N k) fun k => ht.eventually_mem (hN k)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hκ'.and hG)
  refine ⟨n₀, fun n => V' (κ (n + n₀)), ⟨by have := G.hK; linarith, G.rnd, fun n => (G.cnd _ (hd _) (hn₀ _ (Nat.le_add_left _ _)).2.1).rnd, fun n => ?_, fun W hW => ?_,
    fun n s => ?_, fun n => G.sub_closed (hd _) (hn₀ _ (Nat.le_add_left _ _)).2, fun x hx h0 => ?_, fun n => (G.cnd _ (hd _) (hn₀ _ (Nat.le_add_left _ _)).2.1).good⟩⟩
  · refine image_mono (Metric.ball_subset_ball ?_)
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ κ (n + n₀) := Nat.cast_nonneg _
    linarith
  · have h1 : (fun z : ℂ => pt z) ⁻¹' W ∈ 𝓝 (0 : ℂ) := OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hW
    obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have h3 : Tendsto (fun n => κ (n + n₀)) atTop atTop := hκ.comp (tendsto_add_atTop_nat n₀)
    filter_upwards [h3.eventually_ge_atTop k] with n hn
    rintro _ ⟨z, hz, rfl⟩
    refine h2 (Metric.ball_subset_ball ?_ hz)
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hk.le
  · have h4 := hn₀ _ (Nat.le_add_left n₀ n)
    exact hJ _ _ (hd _) h4.2.1 h4.1 s
  · rw [← G.rnd.band.2.2.2 G.hK] at hx
    obtain ⟨V, hV, h1⟩ := exists_late_nhd G.whole hx h0
    have h2 : Tendsto (fun n => (d (n + n₀)).tip K w u g) atTop (𝓝 (pt 0)) := ht.comp (tendsto_add_atTop_nat n₀)
    filter_upwards [h2.eventually_mem hV] with n hn
    have h4 := (hn₀ _ (Nat.le_add_left n₀ n)).2
    have hR := (G.cnd _ (hd (n + n₀)) h4.1).rnd
    obtain ⟨ρ, hρ, e⟩ := G.pre _ (hd (n + n₀)) h4
    rw [← G.closed_eq (hd _) h4.1]
    have h5 : (radialPath K w u g).run ρ = (d (n + n₀)).tip K w u g := by
      rw [← hR.fin, e]
      exact (N47_3Fin.run_part_one _ _ _).symm
    have h6 := h1 _ hn ⟨ρ, hρ, h5⟩
    obtain ⟨-, b2, b3, -⟩ := run_firstTime_mem (Y := radialPath K w u g) isClosed_singleton hρ (mem_singleton_iff.2 h5)
    unfold Curve.through at h6
    have h7 : x ∈ ((radialPath K w u g).part 0 ((radialPath K w u g).firstTime {(d (n + n₀)).tip K w u g})).trace := h6
    rw [N47_3Fin.trace_part _ le_rfl b2.1 b2.2] at h7
    rw [e, N47_3Fin.trace_part _ le_rfl hρ.1 hρ.2]
    exact image_mono (Icc_subset_Icc_right b3) h7

end Gut

end IGBlueprint.Lib.N47_4Fin
