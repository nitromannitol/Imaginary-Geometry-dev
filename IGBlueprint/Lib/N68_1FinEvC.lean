import IGBlueprint.Lib.N68_1FinEvB
import IGBlueprint.Lib.N68_1FinTrn

/-!
# Node 68.1: the event of the cell and the clauses `Cel`

`rd`: the paths of the cell for one side. `Pre.cnd_of`, `Pre.cel_cnd`: the clauses `Cnd` for both sides are the clauses `Cel`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

/-- The paths of the cell. -/
def rd (d : TargetFrame) (D₀ : RoundCell) (u : ℂ) (s : Side) : Rd where
  P := ![(fullLift d.K d.w u d.g).run, fun r => coverIn u ((fullLift d.K d.w u d.g).run r), (geometricBanks d.K d.w u d.g s).run,
    fun r => coverIn u ((geometricBanks d.K d.w u d.g s).run r),
    (interiorTarget d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)).run, fun r => d.toCell D₀ (realPt r)]
  x₀ := d.toCell D₀ (pt 0)
  b := D₀.b.innerWord d.K

theorem ft_eq {c : Curve} {A : Set Sph} {t : ℝ} (ht : t ∈ I) (hA : c.run t ∈ A) (h : ∀ r ∈ I, c.run r ∈ A → ¬ r < t) : c.firstTime A = t := by
  refine le_antisymm (N4_1.firstTime_le ht hA) (le_csInf (insert_nonempty _ _) ?_)
  rintro r (rfl | ⟨hr, h1⟩)
  · exact ht.2
  · exact not_lt.1 (h r hr h1)

theorem ft_lt {c : Curve} {A : Set Sph} {r : ℝ} (hr : r ∈ I) (hA : c.run r ∈ A) : ¬ r < c.firstTime A := not_lt.2 (N4_1.firstTime_le hr hA)

/-- The image of a closed shore is the closure of the image of its rational points. -/
theorem shore_eq {F : SphereMap} (hF : ContinuousOn F (closure half)) (s : Side) :
    closure (range fun ρ : {ρ : ℚ // (ρ : ℝ) ∈ s.ray} => F (realPt (ρ : ℚ))) = F '' closure s.physicalRay := by
  have h1 : closure s.physicalRay ⊆ closure half := closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact N47_2Fin.real_cl y) isClosed_closure
  refine Subset.antisymm (closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn (hF.mono h1)).isClosed) ?_
  · rintro _ ⟨⟨ρ, hρ⟩, rfl⟩
    exact ⟨_, subset_closure ⟨_, hρ, rfl⟩, rfl⟩
  · refine (hF.mono h1).image_closure.trans (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hG : Continuous fun r : ℝ => F (realPt r) := hF.comp_continuous ChartChoice.continuous_realPt fun r => N47_2Fin.real_cl r
    have ho : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
    have h2 := Rat.isDenseEmbedding_coe_real.dense.open_subset_closure_inter ho hx
    refine closure_mono ?_ (image_closure_subset_closure_image hG (mem_image_of_mem _ h2))
    rintro _ ⟨_, ⟨h3, ρ, rfl⟩, rfl⟩
    exact ⟨⟨ρ, h3⟩, rfl⟩

/-- The value at a real point from the rational points. -/
theorem near_iff {G : ℝ → Sph} (hG : Continuous G) (v : ℝ) (q : Sph) :
    (∀ n : ℕ, ∃ ρ : ℚ, |(ρ : ℝ) - v| < 1 / ((n : ℝ) + 1) ∧ dist (G ρ) q < 1 / ((n : ℝ) + 1)) ↔ q = G v := by
  constructor
  · intro h
    choose ρ h1 h2 using h
    have e1 : Tendsto (fun n => ((ρ n : ℚ) : ℝ)) atTop (𝓝 v) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have e2 : Tendsto (fun n => G (ρ n)) atTop (𝓝 q) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h2 n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    exact tendsto_nhds_unique e2 ((hG.tendsto v).comp e1)
  · rintro rfl n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have ho : IsOpen {r : ℝ | |r - v| < 1 / ((n : ℝ) + 1) ∧ dist (G r) (G v) < 1 / ((n : ℝ) + 1)} :=
      (isOpen_lt (f := fun r : ℝ => |r - v|) (by fun_prop) continuous_const).inter (isOpen_lt (f := fun r : ℝ => dist (G r) (G v)) (hG.dist continuous_const) continuous_const)
    obtain ⟨ρ, h1⟩ := Rat.isDenseEmbedding_coe_real.dense.exists_mem_open ho ⟨v, by simpa using hn⟩
    exact ⟨ρ, h1⟩

variable {d : TargetFrame} {u : ℂ} {C : Chamber} {D₀ : RoundCell}

namespace Pre

variable (S : Pre d u C D₀)
include S

theorem line_cont : Continuous fun r : ℝ => d.toCell D₀ (realPt r) :=
  S.cht.strip.1.1.2.comp_continuous ChartChoice.continuous_realPt fun r => N47_2Fin.real_cl r

theorem ban (s : Side) : IGBlueprint.Lib.N56_9Fin.Ban u (geometricBanks d.K d.w u d.g s) := N56_9Fin.ban_of S.shape S.hu s

/-- The paths are continuous. -/
theorem rd_cont (s : Side) (i : Fin 6) : ContinuousOn ((rd d D₀ u s).P i) I := by
  fin_cases i
  · exact (N59_2Fin.continuous_run _).continuousOn
  · exact cin_run_cont S.hu S.lifted
  · exact (N59_2Fin.continuous_run _).continuousOn
  · exact (S.ban s).cont.comp (N59_2Fin.continuous_run _).continuousOn fun t ht => ⟨t, ht, rfl⟩
  · exact (N59_2Fin.continuous_run _).continuousOn
  · exact S.line_cont.continuousOn

theorem shore (s : Side) (x : Sph) : ¬ 0 < shd s (fun ρ => (rd d D₀ u s).P 5 ρ) x ↔ x ∈ d.toCell D₀ '' closure s.opp.physicalRay := by
  rw [shd_pos, ← shore_eq S.cht.strip.1.1.2]; rfl

/-- **The clauses `Cnd` hold.** -/
theorem cnd_of (hD : DiscOK d D₀ u) (hi : pole ∉ (interiorTarget d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)).trace) (hC : Cel d D₀ u) (s : Side) :
    ∃ a β v t p q, Cnd s (rd d D₀ u s) a β v t p q := by
  obtain ⟨a, P, h⟩ := S.exists_lft hD hC.once
  obtain ⟨b1, -, -, b4, b5⟩ := S.inner_banks h
  obtain ⟨a', P', ha', -, hf'⟩ := S.exists_at hD
  set L := fullLift d.K d.w u d.g with hL
  set Z := geometricBanks d.K d.w u d.g with hZ
  set Z' := geometricBanks d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀) with hZ'
  have hAf : (N64_2Fin.entered d C).finish = d.toCell D₀ (pt 0) := S.frm.lead_finish.trans S.frm.cell_zero.symm
  have haI : a ∈ I := ⟨h.cut.mem.1, h.cut.mem.2.le⟩
  have hbef : ∀ r ∈ I, coverIn u (L.run r) = d.toCell D₀ (pt 0) → ¬ r < a := fun r hr e hlt => h.cut.before r ⟨hr.1, hlt⟩ (e.trans hAf.symm)
  have hafirst : L.firstTime {x | coverIn u x = d.toCell D₀ (pt 0)} = a := ft_eq haI (h.cut.at'.trans hAf) hbef
  obtain ⟨v, v1, v2, v3, t, ht, v4, v5⟩ := hC.ride s
  rw [hafirst] at ht v5
  set β := (Z s).firstTime {L.run a} with hβd
  have hβ : β ∈ I := N4_1.firstTime_mem _ _
  have hZs : (Z' s).trace ⊆ closure half := (N47_2Fin.walk_closed s).trans b4
  have hβr : (Z s).run β = L.run a := by
    have e1 : ((Z' s).map P).finish = P (Z' s).finish := (N7_4Fin.map_facts' (h.up.cont.mono hZs)).2.1
    have e2 : (Z' s).finish = pole := (N56_9Fin.ban_of b1 S.cht.hq s).finish
    have e3 : ((Z s).part 0 β).finish = (Z s).run β := by
      show ((Z s).part 0 β).run 1 = _
      rw [N17_1Fin.part_run _ hβ ⟨zero_le_one, le_rfl⟩, mul_one]
    rw [← e3, ← h.up.start, ← e2, ← e1, b5 s]; rfl
  have htI : t ∈ I := ⟨ht.1, ht.2.trans hβ.2⟩
  refine ⟨a, β, v, t, L.run a, d.toCell D₀ (realPt v), ?_⟩
  constructor
  · exact ⟨a, haI, rfl, rfl⟩
  · exact ⟨a, haI, rfl, h.cut.at'.trans hAf⟩
  · rintro ⟨r, hr, e, hlt⟩; exact hbef r hr e hlt
  · rintro ⟨r, hr, e, hne⟩; exact hne (hC.once a haI r hr e.symm hafirst.symm)
  · exact ⟨β, hβ, rfl, hβr⟩
  · rintro ⟨r, hr, e, hlt⟩; exact ft_lt hr (A := {L.run a}) e hlt
  · exact ⟨t, htI, rfl, v4⟩
  · rintro ⟨r, hr, e⟩; exact hi ⟨r, hr, e⟩
  · rintro ⟨r, hr, x, hx, hlt, e⟩; exact absurd (v3 x hx ⟨r, hr, e⟩) (not_le.2 hlt)
  · rintro ⟨r, hr, h1, h2⟩; exact (S.shore s _).2 (v5 r h1) h2
  · exact ht.2
  · exact v1
  · exact v2
  · exact (near_iff S.line_cont v _).2 rfl

/-- **The clauses `Cnd` for both sides give `Cel`.** -/
theorem cel_cnd (hD : DiscOK d D₀ u) (h : ∀ s, ∃ a β v t p q, Cnd s (rd d D₀ u s) a β v t p q) : Cel d D₀ u := by
  set L := fullLift d.K d.w u d.g with hL
  have hfirst : ∀ {s a β v t p q}, Cnd s (rd d D₀ u s) a β v t p q → L.firstTime {x | coverIn u x = d.toCell D₀ (pt 0)} = a ∧ a ∈ I ∧ L.run a = p := by
    intro s a β v t p q c
    obtain ⟨_, ha, rfl, e1⟩ := c.a1
    obtain ⟨_, -, rfl, e2⟩ := c.a2
    exact ⟨ft_eq ha e2 fun r hr e hlt => c.a3 ⟨r, hr, e, hlt⟩, ha, e1⟩
  have hO : OnceOK d D₀ u := by
    obtain ⟨a, β, v, t, p, q, c⟩ := h .left
    obtain ⟨h1, h2, h3⟩ := hfirst c
    intro t' ht' r hr e e'
    have h4 : t' = a := e'.trans h1
    by_contra hne
    exact c.a4 ⟨r, hr, by show L.run r = p; rw [← h3, ← h4]; exact e.symm, by rw [← h4]; exact hne⟩
  have hex : pole ∉ (interiorTarget d.K (D₀.b.innerWord d.K) (d.relative D₀ u) (d.gapField D₀)).trace := by
    obtain ⟨a, β, v, t, p, q, c⟩ := h .left
    rintro ⟨r, hr, e⟩; exact c.e1 ⟨r, hr, e⟩
  refine ⟨hO, fun s => ?_, S.exit_of hD hO hex, hD⟩
  obtain ⟨a, β, v, t, p, q, c⟩ := h s
  obtain ⟨h1, h2, h3⟩ := hfirst c
  obtain ⟨_, hβ, rfl, e1⟩ := c.b1
  obtain ⟨_, ht, rfl, e2⟩ := c.t1
  have hq : q = d.toCell D₀ (realPt v) := (near_iff S.line_cont v q).1 c.q1
  rename_i β t
  have hβf : (geometricBanks d.K d.w u d.g s).firstTime {L.run a} = β :=
    ft_eq hβ (by show _ = _; rw [h3]; exact e1) fun r hr e hlt => c.b2 ⟨r, hr, by rw [← h3]; exact e, hlt⟩
  refine ⟨v, c.v1, c.v2, fun x hx ⟨r, hr, e⟩ => ?_, ?_⟩
  · by_contra hn
    exact c.v3 ⟨r, hr, x, hx, not_le.1 hn, e⟩
  · simp only [h1, hβf, ← hL]
    exact ⟨t, ⟨ht.1, c.t2⟩, (e2 : _ = q).trans hq, fun r hr => (S.shore s _).1 fun hp => c.r1 ⟨r, ⟨ht.1.trans hr.1, hr.2.trans hβ.2⟩, hr, hp⟩⟩

end Pre

end IGBlueprint.Lib.N68_1Fin
