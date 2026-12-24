import IGBlueprint.Lib.N69_4FinSeeCht
import IGBlueprint.Lib.N69_1FinBnk
import IGBlueprint.Lib.N69_1FinGer

/-!
# Node 69.4, `SeedStep`: the statement for one field

`Wld`: the data of the first copy at its source. `Pln`: the picture in the plane at the target. `seed_det`: from these the path of a program in the first copy has a
common beginning with the ray from the target.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N69_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N69_2Fin (gapV chtV Rm Unfold StemGood gap_ne)
open IGBlueprint.Lib.N69_3Fin (toO toD toD_cont way dat fldO pln Able planOf_valid' pln_extreme dat_valid fldO_eq)
open IGBlueprint.Lib.N62_6Fin (Together)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {K θ ρ l : ℝ} {w : Word} {u : ℂ} {g : HField} {D : HitBook} {q : HitProgram} {Ψ : SphereMap} {G Gc : HField → Curve} {E Tq : Set HField} {v : Word}

/-- **The two lines from the source of the first copy**, compared with two lines which are related at all scales. -/
def Wld (K α ρ : ℝ) (G : HField → Curve) (E : Set HField) (b : Steps) (f : HField) : Prop :=
  ∃ (h' : HField) (L' E' : Curve), N65_1Fin.Agr (ball 0 (ρ / 2)) f h' ∧
    Together (ball 0 (ρ / 2)) (fst (dual K) b (π / 2) f).path L' ∧ Together (ball 0 (ρ / 2)) (fst (dual K) b α f).path E' ∧
      ∀ c : ℚ, ∀ hc : (0:ℝ) < c, Wo (dual K) G E (L'.map (dilation c)) (E'.map (dilation c)) (dilField hc (shift h' (α * chi (dual K))))

/-- **The picture in the plane at the target.** -/
def Pln (K θ : ℝ) (w : Word) (u : ℂ) (Tq : Set HField) (Gc : HField → Curve) (g : HField) : Prop :=
  ∃ (x : WPField (sd (dual K)).r) (V : Window) (n : ℤ) (b T T' : ℝ) (κ : Side → ℝ → ℝ), Pf K u Tq Gc θ x ∧
    Agr (sd (dual K)).r (ctr u) (π * chi (dual K)) V (centeredOut (dual K) g) x.rep ∧ (∀ ζ : ℂ, ζ.re < b → ctr u + Complex.exp ζ ∈ points V) ∧
      Grm u (geometricBanks K w u g) (fullLift K w u g) (trn n (lo K x)) (trn n (up K x)) 0 b T T' κ ∧
        Goes (dual K) (θ - π) (w.outerSteps K) (ctr u) (centeredOut (dual K) g) (ryO K θ x)

theorem wo_good {k : ℝ} {A B : Curve} {f : HField} (h : ∀ c : ℚ, ∀ hc : (0:ℝ) < c, Wo k G E (A.map (dilation c)) (B.map (dilation c)) (dilField hc f)) :
    N5_3Fin.Good A ∧ N5_3Fin.Good B := by
  have h1 := h 1 (by norm_num)
  have e : dilation ((1:ℚ):ℝ) = id := by
    funext x
    rcases x with _ | z
    · rfl
    · show pt (((((1:ℚ):ℝ)):ℂ) * z) = pt z
      norm_num
  rw [e, N1_1.map_id, N1_1.map_id] at h1
  exact ⟨h1.gA, h1.gB⟩

/-- **The statement for one field.** -/
theorem seed_det (hK : narrow K) (hu : u ∈ H) (hG : Eqv (dual K) v G E) (hS : StemGood u (N69_2Fin.low K w u g) (N69_2Fin.stm K w u g) l)
    (hU : Unfold u (N69_2Fin.low K w u g) (N69_2Fin.stm K w u g) l Ψ) (h0 : toO (N69_2Fin.low K w u g) 0 (pt 0) = pt (N69_2Fin.low K w u g).z)
    (hB : ∀ s, (geometricBanks K w u g s).precedes (chtV (N69_2Fin.low K w u g) 0 Ψ pole) (chtV (N69_2Fin.low K w u g) 0 Ψ (pt 0)) ∧ (way D K u (N69_2Fin.low K w u g) 0 (.extreme s)).map (chtV (N69_2Fin.low K w u g) 0 Ψ ∘ exchange) =
      (geometricBanks K w u g s).between (chtV (N69_2Fin.low K w u g) 0 Ψ pole) (chtV (N69_2Fin.low K w u g) 0 Ψ (pt 0)))
    (hP : ∀ p : HitProgram, p = q ∨ (∃ s, p = .extreme s) →
      N42_1Fin.Path (dual K) (dat K (N69_2Fin.low K w u g) 0) (pln D u (N69_2Fin.low K w u g) 0 p) (fldO K (N69_2Fin.low K w u g) 0))
    (hq : Able q) (hθ : q.first ∈ strictAngles) (hav : q.avoids D (pt 0)) (hρ : 0 < ρ) (hf : Flat (dual K) (dat K (N69_2Fin.low K w u g) 0) ρ)
    (hW : Wld K (q.first - π) ρ G E (dat K (N69_2Fin.low K w u g) 0) (fldO K (N69_2Fin.low K w u g) 0))
    (hp : properShape K w u g (geometricBanks K w u g)) (hPl : Pln K q.first w u (Ts K (q.first * chi (dual K)) Gc G E) Gc g)
    (hgo : N64_3Fin.Good (dual K) (q.first - π) (w.outerSteps K) (ctr u) (centeredOut (dual K) g)) :
    ((way D K u (N69_2Fin.low K w u g) 0 q).map (toD u (N69_2Fin.low K w u g) 0)).initialAgreement (origin q K w u g) := by
  have hk : flowing (dual K) := N56_9Fin.flowing_dual hK.1
  have hπ := Real.pi_pos
  set a := N69_2Fin.low K w u g with ha
  set Z := geometricBanks K w u g with hZ
  set Θ := chtV a 0 Ψ ∘ exchange with hΘd
  have hz := hS.slit
  have hg : gapV a 0 ≠ 0 := gap_ne hz.mid
  have hΘ : Up Θ := cht_up hg hU
  have hΘ0 : Θ (pt 0) = pt 0 := cht_zero hu hg hU hS.seed h0
  have hF : ContinuousOn (toD u a 0) (closure half) := toD_cont hu hz hg
  have hb := dat_valid K a 0
  have hB0 : ball (0:ℂ) (ρ / 2) ∈ 𝓝 0 := ball_mem_nhds _ (by linarith)
  obtain ⟨h', L', E', w1, w2, w3, w4⟩ := hW
  obtain ⟨gL, gE⟩ := wo_good w4
  obtain ⟨-, hX, -, -, hO⟩ := hp
  have hZs : ∀ s, (Z s).Simple := fun s => (hO.1.1.1 s).1
  have hZ0 : ∀ s, (Z s).run 0 = pt 0 := fun s => ((hO.1.1.1 s).2.1).trans hX
  -- the paths of the two extreme programs are on the banks
  have hpc : ∀ p : HitProgram, p = q ∨ (∃ s, p = .extreme s) → (pln D u a 0 p).valid ∧ (way D K u a 0 p).trace ⊆ closure half ∧ (way D K u a 0 p).start = pt 0 ∧
      ((way D K u a 0 p).Nontrivial → (way D K u a 0 p).Simple) := fun p hp => by
    have hab : Able p := by rcases hp with rfl | h; exacts [hq, Or.inr h]
    have hv : (pln D u a 0 p).valid := planOf_valid' (D := D) (hF.mono subset_closure) hab
    obtain ⟨-, b2, b3, b4, -⟩ := N42_1Fin.works_of hk hb hv (hP p hp)
    exact ⟨hv, b3, b2, b4⟩
  have hbk : ∀ s, ∀ x ∈ (way D K u a 0 (.extreme s)).trace, Θ x ∈ (Z s).trace := fun s x hx => by
    have h1 := (hpc _ (Or.inr ⟨s, rfl⟩)).2.1
    have h2 : Θ x ∈ ((way D K u a 0 (.extreme s)).map Θ).trace := by
      rw [(N59_2Fin.map_facts' (N4_1.isCompact_trace _) subset_rfl (hΘ.cont.mono h1)).2.2]; exact mem_image_of_mem _ hx
    rw [(hB s).2] at h2
    exact N56_7Fin.between_sub (hB s).1 h2
  have hPs : ∀ s, N42_1Fin.Path (dual K) (dat K a 0) [foreverTurn s.θ s] (fldO K a 0) := fun s => pln_extreme D u a 0 s ▸ hP _ (Or.inr ⟨s, rfl⟩)
  have hws : ∀ s, way D K u a 0 (.extreme s) = (Outward.result (dual K) (dat K a 0) [foreverTurn s.θ s] (fldO K a 0)).state.past := fun s => by
    rw [← pln_extreme D u a 0 s]; rfl
  -- the right bank
  obtain ⟨ε, hε, r1⟩ := first_side (s := .right) hk hb (hPs _) (N47_2Fin.side_valid _) (flat_right hk hb hρ hf)
  have hR : ∀ y ∈ Icc 0 ε, Θ (realPt y) ∈ (Z .right).trace := fun y hy => hbk _ _ (by
    rw [hws]; exact r1 y (by simpa [Side.sign] using hy.1) (by simpa [Side.sign] using hy.2))
  -- the left bank
  have eL : Side.left.θ = π / 2 := by simp [Side.θ, Side.sign]
  obtain ⟨l1, l2, l3⟩ := first_way (i := foreverTurn Side.left.θ .left) hk (N47_2Fin.side_valid _) (hPs .left) rfl
    (by show (N42_1Fin.turnW _ _ Side.left.θ).ready; rw [eL]; exact (flat_ready hk hb hρ hf (by linarith) le_rfl).1) ENNReal.zero_lt_top
  have l4 := reg_simple l1 l2
  rw [show (foreverTurn Side.left.θ .left).θ = π / 2 from eL] at l3 l4
  obtain ⟨ε', hε', c1⟩ := chain hB0 w2 l4 gL.1 gL.2.1 l3
  have hL : ∀ y ∈ Icc 0 ε', Θ (L'.run y) ∈ (Z .left).trace := fun y hy => hbk _ _ (by rw [hws]; exact c1 y hy)
  obtain ⟨T₂, σR, σL, N⟩ := nr_of hΘ hZs (fun s => (hZ0 s).trans hΘ0.symm) gL hε hε' hR hL
  -- the strand
  have hlen : 0 < q.letters.length := List.length_pos_of_ne_nil hq.ne
  have hi := N47_3Fin.planOf_get (p := q) (D := D) (F := toD u a 0) hlen
  rw [first_letter] at hi
  have hα : -(π / 2) < q.first - π ∧ q.first - π < π / 2 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  obtain ⟨hv, y1, y2, y3⟩ := hpc q (Or.inl rfl)
  have hrd := (flat_ready hk hb hρ hf hα.1 hα.2.le).1
  have hPq := hP q (Or.inl rfl)
  have hregq : N42_1Fin.Reg _ (fst (dual K) (dat K a 0) (q.first - π) (fldO K a 0)) :=
    ini_strand' (k := dual K) (b := dat K a 0) (h := fldO K a 0) (q.first - π) ▸
      (hPq.launch 0 _ hi ⟨rfl, (ini_turn' (k := dual K) (b := dat K a 0) (h := fldO K a 0) (q.first - π)).symm ▸ hrd⟩).ok.reg
  obtain ⟨s1, s2, s3⟩ := first_way hk hv hPq hi hrd
    (test_pos hF (N69_3Fin.aim_closed 0) (by rw [toD_zero hu hS.seed h0]; exact aim_zero hav) hregq _)
  obtain ⟨ε₁, hε₁, d1⟩ := chain hB0 w3 (reg_simple s1 s2) gE.1 gE.2.1 s3
  have hYn : (way D K u a 0 q).Nontrivial := by
    obtain ⟨c, f1, f2, -⟩ := s3
    exact Set.Nontrivial.mono (show c.trace.Nontrivial from f1) (N49_3Fin.trace_prefix f2)
  -- the plane
  obtain ⟨x, V, n, b, T, T', κ, P, hA, hV, M, hgoe⟩ := hPl
  have hMd := P.pg.mid.trn P.sht.la P.sht.lc n
  obtain ⟨R₀, hR₀⟩ := start_of hu hgo hgoe hMd.lk fun r => (N29_5Fin.exp_deck n _).trans (P.emd r)
  obtain ⟨R, hRR, hOm, hon⟩ := line_on hK.1 hG P.pg P.sht.la P.sht.lc M hX hZs hO.1.1.2.1 hV hA hz hg hU rfl hΘ hΘ0 N gL (by linarith : 0 < ρ / 2)
    (by rw [← fldO_eq rfl]; exact w1) gE w4 y1 hε₁.1 d1 R₀
  obtain ⟨t, ht, e1⟩ := hR₀ R hRR hOm
  refine agree_line hu hMd.lk hOm hΘ hΘ0 (fun p hp => cht_disk hu hg hU hp) hF (y3 hYn) y2 y1 hon ⟨t, ⟨ht.1.le, ht.2.le⟩, e1.symm⟩
    (dc_line hu hz hg hU hΘ0 hMd.lk hOm y2 y1 hon)

end IGBlueprint.Lib.N69_4Fin
