import MoT.S13GK
import MoT.S13GL
import MoT.S13VK
import MoT.S13GB

/-!
# 13.G, part M: what almost every pair of sides, and almost every bead with its rays, has

`tame_sides`: a pair of chains of law `P_x ⊗ P_y` consists of chains of tame fields. `Ray1 γ h W`: a simple removable chord without area, with times off
each real ray. `bead_facts`: a thick bead with an independent fan.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good shore)
open scoped ENNReal

namespace MoT.S13G

open MoT.Anc MoT.S13C0

open S13V (prob_aux)

variable {γ x y : ℝ}

/-! ## Representations -/

theorem exists_tame (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) :
    ∃ ρ : Measure (RawChain HField), IsProbabilityMeasure ρ ∧ Represents γ w ρ ∧ (∀ᵐ r ∂ρ, Sk13.RegChain γ r) ∧ ∀ᵐ r ∂ρ, Tame γ r := by
  obtain ⟨ρ, h1, h2⟩ := S13V.exists_rep hγ hw
  exact ⟨ρ, S13V.prob_rep h1, h1, h2.mono fun _ h => h.1, h2.mono fun r h => tame_of_reg h.1 ((S13V.infC_iff (S13V.reading_at h.1)).1 h.2)⟩

theorem keyed_pair (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) : Keyed ((auxLaw γ x).prod (auxLaw γ y)) := by
  obtain ⟨ρ, -, h1, h2, -⟩ := exists_tame hγ hx
  obtain ⟨ρ', -, h1', h2', -⟩ := exists_tame hγ hy
  exact (keyed_of_reg h1 h2).prod (keyed_of_reg h1' h2')

theorem tame_sides (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → Chain (Bead γ) × Chain (Bead γ)} (hS : HasLawOn P S ((auxLaw γ x).prod (auxLaw γ y))) :
    ∀ᵐ ω ∂P, ∃ r r', Tame γ r ∧ Tame γ r' ∧ S ω = (plainBeads γ r, plainBeads γ r') := by
  obtain ⟨ρ, p1, h1, -, h2⟩ := exists_tame hγ hx
  obtain ⟨ρ', p2, h1', -, h2'⟩ := exists_tame hγ hy
  have : StandardBorelSpace (Option (ℝ × HField)) := Lib.N79_1Std.option_standard
  have : StandardBorelSpace (RawChain HField) := inferInstanceAs (StandardBorelSpace (ℕ → Option (ℝ × HField)))
  have hm := measurable_plainBeads γ
  have hl : HasLawOn (ρ.prod ρ') (Prod.map (plainBeads γ) (plainBeads γ)) ((auxLaw γ x).prod (auxLaw γ y)) :=
    ⟨(hm.prodMap hm).aemeasurable, by rw [← Measure.map_prod_map _ _ hm hm, h1.2, h1'.2]⟩
  have hG : ∀ᵐ q ∂ρ.prod ρ', q ∈ {q : RawChain HField × RawChain HField | Tame γ q.1 ∧ Tame γ q.2} := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ρ) (ν := ρ')).ae h2, (Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := ρ')).ae h2'] with q a b
      using ⟨a, b⟩
  filter_upwards [pull (keyed_pair hγ hx hy) hl hS hG] with ω ⟨q, hq, e⟩
  exact ⟨q.1, q.2, hq.1, hq.2, e.symm⟩

/-! ## One ray -/

/-- A simple chord, removable, without area, with times off each real ray in every interval of times. -/
structure Ray1 (γ : ℝ) (h : HField) (W : Curve) : Prop where
  good : Good W
  rem : LocRemHomeo IGBlueprint.H W.finiteTrace
  dense : ∀ s, Dense1 W s
  null : qArea γ h W.finiteTrace = 0

/-- One piece on the side `s`. -/
def Lone (W : Curve) (s : Side) : Prop := ∃ p, Pc W s p ∧ ∀ p', Pc W s p' → p'.U = p.U

theorem lone_of {W : Curve} {s : Side} (hc : Good W) (h : ∃! A, S12G.OnSide W s A) : Lone W s := by
  obtain ⟨A, ⟨q, hq, hs, -⟩, hu⟩ := h
  obtain ⟨p, hp, hU, -⟩ := S13C1.pocket_piece_times hc hq
  rw [hs] at hp
  refine ⟨p, hp, fun p' hp' => ?_⟩
  obtain ⟨q', hq', hs', hU', -⟩ := S13C1.piece_pocket_times hc hp'
  have e : points q'.dom = points q.dom := (hu _ ⟨q', hq', hs', rfl⟩).trans (hu _ ⟨q, hq, hs, rfl⟩).symm
  rw [← hU', hU]
  show pt '' points q'.dom = pt '' points q.dom
  rw [e]

theorem thin_of_null {W : Curve} {s : Side} (h : volume W.realTrace = 0) : Thin W s := fun x y hxy _ hsub => by
  have h1 := measure_mono_null hsub h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

theorem chord_facts (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) : ∀ᵐ c ∂adjLaw (γ ^ 2) (x - 2) (y - 2),
    Good c ∧ LocRemHomeo IGBlueprint.H c.finiteTrace ∧ (∀ s, Dense1 c s) ∧ ∀ s : Side, γ ^ 2 / 2 ≤ s.select x y → Lone c s := by
  have hk := S13F.flowing_sq hγ
  filter_upwards [(S12G.chord_geometry hk (by linarith : -2 < x - 2) (by linarith : -2 < y - 2)).1,
    S12R3.chord_removable hk (by linarith : -2 < x - 2) (by linarith : -2 < y - 2)] with c h1 h2
  have hc : Good c := ⟨h1.simple, h1.chord⟩
  refine ⟨hc, h2.2.homeo, fun s a b ha hab hb => dense_chord hc (thin_of_null h1.null) ha hab hb, fun s hs => lone_of hc (h1.one s ?_).2.1⟩
  show γ ^ 2 / 2 - 2 ≤ s.select (x - 2) (y - 2)
  cases s <;> simp only [Side.select, ite_true, reduceCtorEq, ite_false] at hs ⊢ <;> linarith

/-! ## The rays of a fan -/

variable {n : ℕ}

/-- The total weight on the side `s` of the ray `j`. -/
def wt (v : Fin (n + 1) → ℝ) (j : Fin n) (s : Side) : ℝ :=
  s.select (∑ i ∈ Finset.Iic j.castSucc, v i) (∑ i, v i - ∑ i ∈ Finset.Iic j.castSucc, v i)

theorem wt_pos {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) (j : Fin n) (s : Side) : 0 < wt v j s := by
  cases s
  · show 0 < ∑ i ∈ Finset.Iic j.castSucc, v i
    exact Finset.sum_pos (fun i _ => hv i) ⟨_, Finset.mem_Iic.2 le_rfl⟩
  · show 0 < ∑ i, v i - ∑ i ∈ Finset.Iic j.castSucc, v i
    exact sub_pos.2 (Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ (Fin.last n))
      (fun h => absurd (Finset.mem_Iic.1 h) (not_le.2 (Fin.castSucc_lt_last j))) (hv _) fun i _ _ => (hv i).le)

theorem ray_law (hγ : γ ∈ Ioo 0 2) {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) (j : Fin n) :
    (fanLaw γ v).map (fun c => c j) = adjLaw (γ ^ 2) (wt v j .left - 2) (wt v j .right - 2) := SRO4.fanLaw_marginal hγ v hv j

theorem ray_fan (hγ : γ ∈ Ioo 0 2) {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) (j : Fin n) :
    (fanLaw γ v).map (fun c (_ : Fin 1) => c j) = fanLaw γ ![wt v j .left, wt v j .right] := by
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := Measurable.of_eval fun _ => measurable_id
  rw [SRO4.fanLaw_one hγ (wt_pos hv j .left) (wt_pos hv j .right), ← ray_law hγ hv j, oneCurve, Measure.map_map hc (measurable_pi_apply j)]
  rfl

/-- **A thick bead with an independent fan.** -/
theorem bead_facts (hγ : γ ∈ Ioo 0 2) {R : Measure ℂ → HField} (hR : Measurable R)
    (h1 : ∀ μ : Measure HField, LocGFF hWin μ → ∀ᵐ h ∂μ, ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h)
    {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) {v : Fin (n + 1) → ℝ} (hv : ∀ i, 0 < v i) :
    ∀ᵐ q ∂(thickField γ W).prod (fanLaw γ v), (AreaReadings γ q.1 ∧ 0 < S13R1.sc γ q.1) ∧
      (∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) q.1)) = chg γ hWin (mulChart a) q.1) ∧
      (∀ i, GoodWalls (walls i q.2)) ∧ ∀ j, Ray1 γ q.1 (q.2 j) ∧ ∀ s, γ ^ 2 / 2 ≤ wt v j s → Lone (q.2 j) s ∧ ∀ p, Pc (q.2 j) s p →
        ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) (fld γ q.1 p))) = chg γ hWin (mulChart a) (fld γ q.1 p) := by
  have hp := (SRO4.fanLaw_spec hγ v hv).2.1
  have hk := S13F.flowing_sq hγ
  have f1 := Measure.quasiMeasurePreserving_fst (μ := thickField γ W) (ν := fanLaw γ v)
  have f2 := Measure.quasiMeasurePreserving_snd (μ := thickField γ W) (ν := fanLaw γ v)
  have a1 : ∀ᵐ h ∂thickField γ W, AreaReadings γ h ∧ 0 < S13R1.sc γ h := by
    have h2 := S13V.reg_raw hγ hW
    unfold rawWedge at h2
    rw [ite_eq_left hW] at h2
    filter_upwards [ae_of_ae_map RawChain.measurable_single.aemeasurable h2] with h hh
    have h3 := hh.area 0 0 h rfl
    exact ⟨h3.1, S13R1.sc_pos h3.1 h3.2⟩
  have a2 := (S13C1.walls_geometry hγ v hv).mono fun _ h => h.1
  have a3 : ∀ᵐ c ∂fanLaw γ v, ∀ j, Good (c j) ∧ LocRemHomeo IGBlueprint.H (c j).finiteTrace ∧ (∀ s, Dense1 (c j) s) ∧
      ∀ s : Side, γ ^ 2 / 2 ≤ wt v j s → Lone (c j) s := by
    refine ae_all_iff.2 fun j => ?_
    have h2 := chord_facts hγ (wt_pos hv j .left) (wt_pos hv j .right)
    rw [← ray_law hγ hv j] at h2
    filter_upwards [ae_of_ae_map (measurable_pi_apply j).aemeasurable h2] with c hc
    exact ⟨hc.1, hc.2.1, hc.2.2.1, fun s hs => hc.2.2.2 s (by cases s <;> exact hs)⟩
  have a4 : ∀ᵐ q ∂(thickField γ W).prod (fanLaw γ v), ∀ j, (q.1, q.2 j) ∈ S12N.Null γ := by
    refine ae_all_iff.2 fun j => ?_
    have hm : MeasurableSet {q : HField × (Fin n → Curve) | (q.1, q.2 j) ∈ S12N.Null γ} :=
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) (S12N.meas_Null γ)
    refine (Measure.ae_prod_iff_ae_ae hm).2 (.of_forall fun h => ?_)
    have h2 := S12N.one_bead γ hk (by linarith [wt_pos hv j .left] : -2 < wt v j .left - 2) (by linarith [wt_pos hv j .right] : -2 < wt v j .right - 2) h
    rw [← ray_law hγ hv j] at h2
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h2
  have a5 : ∀ᵐ q ∂(thickField γ W).prod (fanLaw γ v), ∀ j s, ∀ p, Pc (q.2 j) s p →
      ∀ a : ℝ, 0 < a → R (qArea γ (chg γ hWin (mulChart a) (fld γ q.1 p))) = chg γ hWin (mulChart a) (fld γ q.1 p) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun s => ?_
    have hv2 := S13S2.pos2 (wt_pos hv j .left) (wt_pos hv j .right)
    have hp2 := (SRO4.fanLaw_spec hγ _ hv2).2.1
    have h2 := pieces_rule hR h1 W (sideOf s) ((S13C1.walls_geometry hγ _ hv2).mono fun _ h => h.1 (sideOf s))
    have hg : Measurable fun (c : Fin n → Curve) (_ : Fin 1) => c j := Measurable.of_eval fun _ => measurable_pi_apply j
    have e := Measure.map_prod_map (thickField γ W) (fanLaw γ v) measurable_id hg
    rw [Measure.map_id, ray_fan hγ hv j] at e
    rw [e] at h2
    exact ae_of_ae_map (measurable_id.prodMap hg).aemeasurable h2
  filter_upwards [f1.ae a1, f1.ae (h1 _ (S03S2.thick γ W).1), f2.ae a2, f2.ae a3, a4, a5] with q b1 b2 b3 b4 b5 b6
  exact ⟨b1, b2, b3, fun j => ⟨⟨(b4 j).1, (b4 j).2.1, (b4 j).2.2.1, (b5 j).1⟩, fun s hs => ⟨(b4 j).2.2.2 s hs, b6 j s⟩⟩⟩

end MoT.S13G
