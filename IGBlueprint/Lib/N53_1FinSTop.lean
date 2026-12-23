import IGBlueprint.Lib.N53_1FinSBan
import IGBlueprint.Lib.N53_1FinConTwo

/-!
# Node 53.1, `SideStep` from `CellStep`

`Fac`: what one field needs. `facts_ae`: almost every field has it, in all sections. `side_of_cell`: at such a field the arms of a label in its cell (`CellArms`)
give `Between`. **`sideStep_of : CellStep → SideStep`**, and for the walls first **`sideTwo_of : CellTwo → SideTwo`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin
open IGBlueprint.Lib.N36_2Fin (dl dk scaled_dl)

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)
open IGBlueprint.Lib.N42_4Fin (r_pos)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)

variable {K : ℝ} {G : HGraph} {p : Seed} {v u : ℂ} {g : PlaneField}

/-- An arm from `u` which does not end at a finite point. -/
structure ArmE (p : Seed) (g : PlaneField) (u : ℂ) : Prop where
  cont : ∀ e, Continuous (armOf p g u e)
  esc : ∀ e (q : ℂ), ¬ Tendsto (armOf p g u e) atTop (𝓝 q)

/-- What one field needs. -/
def Fac (K : ℝ) (G : HGraph) (p : Seed) (v : ℂ) (g : PlaneField) : Prop :=
  (∃ T φ S, Run (wallLines p (sectorWalls p g)).1 (wallLines p (sectorWalls p g)).2 T (cel K G p g) φ S ∧ (∀ l ∈ T, l.occupied p (sectorWalls p g) ∧ l.scaled) ∧
    lowInterpolation K G p g = strip S ∧ (∀ l ∈ T, (cel K G p g l).trace = closure half) ∧
    ∀ l ∈ T, ∀ a b : unitInterval, a < b → ∃ t, a < t ∧ t < b ∧ (cel K G p g l).run t ∈ half) ∧
  ∀ j : ℤ, ArmE p g (deck j v.log)

theorem esc_ae (hp : p.sector K) (u : ℂ) (α : ℝ) (n : ℤ) : ∀ᵐ x ∂wpField p.r,
    Continuous (regularStart p (shift x.rep (n * p.r)) u α).u ∧ ∀ q : ℂ, ¬ Tendsto (regularStart p (shift x.rep (n * p.r)) u α).u atTop (𝓝 q) := by
  obtain ⟨F, hG, φ, -, h1⟩ := N46_2Fin.ae_graph p hp.2.2.1 (sector_q_lt hp) u α
  filter_upwards [h1] with x ⟨_, g2⟩
  have h2 := (g2 (-n)).1
  rw [N46_2Fin.start_shift (r_pos hp)]
  refine ⟨(deck_cont n).comp h2.1.1, fun q hq => ?_⟩
  refine h2.1.2.2.2.2 (Complex.exp q) ⟨trivial, Complex.exp_ne_zero q⟩ ?_
  refine ((Complex.continuous_exp.tendsto q).comp hq).congr fun t => ?_
  exact exp_deck' n _

theorem facts_ae (H : Inp K G) (hp : p.sector K) (v : ℂ) : ∀ᵐ x ∂wpField p.r, ∀ n : ℤ, Fac K G p v (shift x.rep (n * p.r)) := by
  have hA : ∀ᵐ x ∂wpField p.r, ∀ n j : ℤ, ArmE p (shift x.rep (n * p.r)) (deck j v.log) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
    filter_upwards [esc_ae hp (deck j v.log) (period p.q/4) n, esc_ae hp (deck j v.log) (3*period p.q/4) n] with x h1 h2
    exact ⟨fun e => by cases e; exacts [h2.1, h1.1], fun e => by cases e; exacts [h2.2, h1.2]⟩
  filter_upwards [fil_ae H hp, cells_ae H.narrow hp (N48_3Fin.pair_ae H.narrow H.fill), hA] with x a1 a3 a4 n
  obtain ⟨T, hT, hF⟩ := a1.fam H.narrow
  obtain ⟨φ, S, R⟩ := N48_6Fin.pathStep _ _ _ _ hF
  have Ly := lay_of a1 hT R
  obtain ⟨h1, h2⟩ := a1.shf n
  have hT' : ∀ l ∈ {l | dl l (-n) ∈ T}, l.occupied p (sectorWalls p (shift x.rep (n * p.r))) ∧ l.scaled := fun l hl => by
    have h3 := occ_shf a1.shape h1 h2 (hT _ hl).1
    have h4 := scaled_dl (j := n).2 (hT _ hl).2
    rw [dl_neg'] at h3 h4
    exact ⟨h3, h4⟩
  exact ⟨⟨_, _, _, R.deck h1 h2 fun l hl => cel_shf a1.shape (hT l hl).1 n x.rep, hT', Ly.low_eq n, fun l hl => (a3 n l (hT' l hl).1 (hT' l hl).2).2.2.1,
    fun l hl => (a3 n l (hT' l hl).1 (hT' l hl).2).2.2.2⟩, a4 n⟩

/-- **The past in the logarithmic plane**, for a path which is at the label at the time `τ` first. -/
theorem past_strip {S : ℝ → ℂ} (cS : Continuous S) (top : Tendsto (Complex.re ∘ S) atBot atTop) (bot : Tendsto (Complex.re ∘ S) atTop atBot) {τ : ℝ}
    (hmin : ∀ x, S x = S τ → τ ≤ x) : pastSet (strip S) (S τ) = ps S τ := by
  set F : ℝ → Sph := fun r => pt (stp S r) with hF
  have hc : ContinuousOn F (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (stp_cont cS top bot)
  have hτ : F (Real.sigmoid τ) = packed (S τ) := by show pt (stp S _) = _; rw [stp_sig]; rfl
  have h1 : ∃ r ∈ Icc (0:ℝ) 1, F r = packed (S τ) := ⟨_, sI τ, hτ⟩
  have hin : ∀ {r z}, r ∈ Icc (0:ℝ) 1 → F r = packed z → r ∈ Ioo (0:ℝ) 1 ∧ S (lt r) = z := fun {r z} hr e => by
    have e : stp S r = pk z := OnePoint.coe_injective e
    rcases Icc_cases hr with rfl | rfl | h
    · rw [stp_zero] at e; exact absurd (e ▸ pk_mem _) one_notMem_Diam
    · rw [stp_one] at e; exact absurd (e ▸ pk_mem _) neg_one_notMem_Diam
    · rw [stp_mid S h] at e; exact ⟨h, pk_injective e⟩
  have hf : fst F (packed (S τ)) = Real.sigmoid τ := by
    refine le_antisymm (fst_le (sI τ) hτ) ?_
    obtain ⟨g1, g2⟩ := fst_mem hc h1
    obtain ⟨g3, g4⟩ := hin g1 g2
    rw [← sig_lt g3]
    exact Real.sigmoid_monotone (hmin _ g4)
  have h0 : F 0 ≠ packed (S τ) := fun h => lt_irrefl _ (hin ⟨le_rfl, zero_le_one⟩ h).1.1
  have hσ := sig_mem τ
  have hm : MapsTo (fun s => Real.sigmoid τ * s) (Icc 0 1) (Icc 0 1) := fun s hs => ⟨mul_nonneg hσ.1.le hs.1, (mul_le_of_le_one_right hσ.1.le hs.2).trans hσ.2.le⟩
  ext z
  show packed z ∈ ((Curve.ofFun F).through {packed (S τ)}).trace ↔ _
  rw [through_eq hc h1 h0, hf, N5_2.trace_ofFun (f := fun s => F (Real.sigmoid τ * s)) (hc.comp (by fun_prop) hm)]
  constructor
  · rintro ⟨s, hs, e⟩
    obtain ⟨g1, g2⟩ := hin (hm hs) e
    refine ⟨_, ?_, g2⟩
    refine Real.sigmoid_le_iff.1 ?_
    rw [sig_lt g1]; exact mul_le_of_le_one_right hσ.1.le hs.2
  · rintro ⟨x, hx, rfl⟩
    have h2 : Real.sigmoid x ≤ Real.sigmoid τ := Real.sigmoid_monotone hx
    refine ⟨Real.sigmoid x / Real.sigmoid τ, ⟨div_nonneg (sig_mem x).1.le hσ.1.le, (div_le_one hσ.1).2 h2⟩, ?_⟩
    show pt (stp S (Real.sigmoid τ * (Real.sigmoid x / Real.sigmoid τ))) = _
    rw [mul_div_cancel₀ _ hσ.1.ne', stp_sig]; rfl

/-- **The past of a label from its arms in the cell**, for one field. -/
theorem side_of_cell (F : Fac K G p v g) {j : ℤ} (hu : deck j v.log ∈ sectorInterior p (sectorWalls p g))
    (hC : ∀ l : Lens, l.occupied p (sectorWalls p g) → l.scaled → deck j v.log ∈ points l.dom → ∃ T, CellArms K G p g l (deck j v.log) T) :
    Between (regularArms p g (deck j v.log)).1 (regularArms p g (deck j v.log)).2 (pastSet (lowInterpolation K G p g) (deck j v.log)) := by
  obtain ⟨⟨Λ, φ, S, R, hocc, hlow, hfull, hhit⟩, hE⟩ := F
  obtain ⟨E1, E2⟩ := hE j
  set u := deck j v.log with hud
  -- the cell of the label
  obtain ⟨l₁, h1, h2⟩ := N40_4Fin.exists_incident R.str.la R.str.lc R.str.h1 R.str.h2 hu
  obtain ⟨l, hl, e⟩ := R.all l₁ h1
  have hul : u ∈ points l.dom := by rw [e, h2]; exact mem_connectedComponentIn hu
  obtain ⟨T, M⟩ := hC l (hocc l hl).1 (hocc l hl).2 hul
  have ok := run_ok R hl
  obtain ⟨hw, hwu⟩ : bk l u ∈ H ∧ l.liftMap (bk l u) = u := ⟨(dom_iff ok (dom_cl ok hul)).2 hul, (bk_mem (dom_cl ok hul)).2⟩
  set w := bk l u with hwd
  -- its first visit
  set A₀ := cel K G p g l with hA₀
  set q := exchange (pt w) with hq
  have hqh : q ∈ half := N17_2Raw.mapsTo_exchange_half ⟨w, hw, rfl⟩
  have hqt : q ∈ A₀.trace := by rw [hA₀, hfull l hl]; exact subset_closure hqh
  obtain ⟨f1, f2⟩ := N17_2Step.firstTime_spec hqt
  set s₀ := A₀.firstTime {q} with hs₀
  have hch := R.ch l hl
  have hs01 : s₀ ∈ Ioo (0:ℝ) 1 := by
    refine ⟨lt_of_le_of_ne f1.1 fun h => ?_, lt_of_le_of_ne f1.2 fun h => ?_⟩
    · rw [← h, hch.st] at f2
      obtain ⟨w', hw', h3⟩ := f2 ▸ hqh
      exact N43_5Fin.ne_zero_of_H hw' (OnePoint.coe_injective h3)
    · rw [h, hch.fn] at f2
      obtain ⟨w', hw', h3⟩ := f2 ▸ hqh
      exact OnePoint.coe_ne_infty _ h3
  have hSu : S (φ l s₀) = u := by rw [run_lift R hl f1 (w := w) f2, hwu]
  have L : Loc p (sectorWalls p g) Λ (cel K G p g) φ S l s₀ := ⟨R, hl, hfull, hhit, hs01, hSu ▸ hu⟩
  have hqv : pt (value q) = q := by obtain ⟨w', -, h⟩ := hqh; rw [← h]; rfl
  have hA : (cellPast K G p g l u).trace = (cel K G p g l).run '' Icc 0 s₀ := by
    show ((cel K G p g l).through {pt (value q)}).trace = _
    rw [hqv, N16_1Fin.trace_through]
  have hpast : pastSet (lowInterpolation K G p g) u = ps S (φ l s₀) := by
    rw [hlow, ← hSu]
    refine past_strip R.cS R.top R.bot fun x hx => ?_
    rw [hSu] at hx
    obtain ⟨r, hr, rfl⟩ := Run.time_lens R hl (by rw [hx]; exact hul)
    have hrI := Ioo_subset_Icc_self hr
    refine (R.mono l hl).monotoneOn f1 hrI (N49_5Fin.first_le hrI ?_)
    refine lens_inj R hl (hch.sub ⟨r, hrI, rfl⟩) (subset_closure hqh) ?_
    show unpack (l.chart (exchange ((cel K G p g l).run r))) = unpack (l.chart (exchange q))
    have h3 := R.path l hl r hrI
    rw [hq, N3_2.exchange_exchange]
    exact h3.symm.trans (hx.trans hwu.symm)
  have A : Arr p (sectorWalls p g) l (cellPast K G p g l u) (armOf p g u) T := ⟨E1, E2, M.pos, M.mem, M.dens, M.run, M.past, M.side⟩
  have hB : armPts (regularArms p g u).1 ∪ armPts (regularArms p g u).2 = bpts (armOf p g u) := by
    ext z
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      exacts [⟨.right, t, ht, rfl⟩, ⟨.left, t, ht, rfl⟩]
    · rintro ⟨e, t, ht, rfl⟩
      cases e
      exacts [.inr ⟨t, ht, rfl⟩, .inl ⟨t, ht, rfl⟩]
  rw [hpast]
  refine ⟨hB ▸ A.bdry L hA, ?_, ?_, ?_⟩
  · rw [hB]; rintro _ ⟨e, t, ht, rfl⟩; exact A.arms L hA e ht
  · rw [hB]; exact A.bank L hA (e := .right) rfl
  · rw [hB]; exact A.bank L hA (e := .left) rfl

/-- **`SideStep` from the arms in the cells.** -/
theorem sideStep_of : CellStep → SideStep := fun h K G p v H hp hv => by
  filter_upwards [facts_ae H hp v, h K G p v H hp hv] with x a1 a2 n j g u hu
  exact side_of_cell (a1 n) hu (a2 n j hu)

/-- **The same, first the walls and then the field.** -/
theorem sideTwo_of : CellTwo → SideTwo := fun h K G p v H hp hv =>
  (two_of_full hp (facts_ae H hp v)).imp (h K G p v H hp hv) fun _ a1 a2 n j hu => side_of_cell (a1 n) hu (a2 n j hu)

end IGBlueprint.Lib.N53_1Fin
