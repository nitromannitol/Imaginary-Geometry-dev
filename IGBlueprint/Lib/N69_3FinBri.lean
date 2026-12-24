import IGBlueprint.Lib.N69_3FinRun
import IGBlueprint.Lib.N69_4FinTai

/-!
# Node 69.3: from the programs in the copies to the clauses of the shared main

`copyOk`: the clauses of one copy; `cross`: the junction of the shared main from `Junct`; `apart`: the paths in two copies meet only in a junction.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (gapV clsV cht_out cht_strip Rm_mob cht_pole cht_zero shift_lap down_cont)
open IGBlueprint.Lib.N60_4Fin (run_cont ft ft_mem)

variable {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {l : ℝ} {Ψ : SphereMap} {α : ℕ → ℂ → ℝ} {i : ℕ} {q q' : HitProgram}

section One

variable (hu : u ∈ H) (h : Can K w u g l Ψ α) (hi : i ≤ (low K w u g).index.natAbs)
include h

theorem cht_cont : ContinuousOn (chtV (low K w u g) i Ψ) (closure half) := (cht_strip (h.gap i) h.unf).1.1.2

theorem cht_inj : InjOn (chtV (low K w u g) i Ψ) (closure half) := (cht_strip (h.gap i) h.unf).2

theorem ex_cont : ContinuousOn (chtV (low K w u g) i Ψ ∘ exchange) (closure half) :=
  (cht_cont h).comp N17_2Rev.continuous_exchange.continuousOn fun _ hx => N17_2Raw.mapsTo_exchange hx

theorem ex_inj : InjOn (chtV (low K w u g) i Ψ ∘ exchange) (closure half) := fun x hx y hy e => by
  have h1 := cht_inj h (N17_2Raw.mapsTo_exchange hx) (N17_2Raw.mapsTo_exchange hy) e
  have := congrArg exchange h1
  rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this

include hu hi

variable (hG : CopyGood D K u (low K w u g) i q)
include hG

theorem out_facts : (N69_4Fin.out (cpy K (low K w u g) l Ψ (α i) i) D K u q g).start = chtV (low K w u g) i Ψ pole ∧
    (N69_4Fin.out (cpy K (low K w u g) l Ψ (α i) i) D K u q g).finish = chtV (low K w u g) i Ψ (pt 0) ∧
    (N69_4Fin.out (cpy K (low K w u g) l Ψ (α i) i) D K u q g).trace = (chtV (low K w u g) i Ψ ∘ exchange) '' (way D K u (low K w u g) i q).trace := by
  rw [out_eq hu h hi hG.path]
  obtain ⟨e1, e2, e3⟩ := N59_2Fin.map_facts' (N4_1.isCompact_trace _) subset_rfl ((ex_cont (i := i) h).mono hG.half)
  refine ⟨e1.trans ?_, e2.trans ?_, e3⟩
  · show chtV _ i Ψ (exchange _) = _
    rw [hG.start, N17_2Ends.exchange_pt_zero]
  · show chtV _ i Ψ (exchange _) = _
    rw [hG.finish, N17_2Ends.exchange_pole]

/-- The path of a copy is on the piece of the lift. -/
theorem out_sub : (N69_4Fin.out (cpy K (low K w u g) l Ψ (α i) i) D K u q g).trace ⊆
    (fullLift K w u g).run '' Icc (ft (fullLift K w u g) (chtV (low K w u g) i Ψ (pt 0))) (ft (fullLift K w u g) (chtV (low K w u g) i Ψ pole)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, jc, -⟩ := h.acc
  obtain ⟨-, -, -, -, -, j1, j2, -⟩ := jc ⟨i, Nat.lt_succ_of_le hi⟩
  have hch : (cpy K (low K w u g) l Ψ (α i) i).chord K u g = (chdV (low K w u g) i K).map (chtV (low K w u g) i Ψ) := by
    show (N47_2Fin.jointGraph ((K,wrdV (low K w u g) i K),(cpy K (low K w u g) l Ψ (α i) i).field K u g)).map _ = _
    rw [(h.sheet i hi).2]; rfl
  have e1 : ((chdV (low K w u g) i K).map (chtV (low K w u g) i Ψ)).trace = chtV (low K w u g) i Ψ '' (chdV (low K w u g) i K).trace :=
    N67_1Fin.trace_map' ((cht_cont h).mono (h.dom i hi))
  have e2 := congrArg Curve.trace (hch.symm.trans j2)
  rw [e1] at e2
  rw [(out_facts hu h hi hG).2.2, image_comp]
  refine (image_mono hG.chord).trans (e2.subset.trans ?_)
  exact (N15_1.trace_part _ (ft_mem _ _).1 j1.2.2 (ft_mem _ _).2).subset

/-- The path of a copy in the disk. -/
theorem out_disk (hX : ContinuousOn (coverDisk u) (fullLift K w u g).trace) :
    (N69_4Fin.out (cpy K (low K w u g) l Ψ (α i) i) D K u q g).map (coverDisk u) = (way D K u (low K w u g) i q).map (toD u (low K w u g) i) := by
  have h1 := (ex_cont (i := i) h).mono hG.half
  have h2 : ContinuousOn (coverDisk u) ((chtV (low K w u g) i Ψ ∘ exchange) '' (way D K u (low K w u g) i q).trace) := by
    rw [← (out_facts hu h hi hG).2.2]
    exact hX.mono ((out_sub hu h hi hG).trans (image_mono (Icc_subset_Icc (ft_mem _ _).1 (ft_mem _ _).2)))
  rw [out_eq hu h hi hG.path, N67_1Fin.map_map' h1 h2]
  exact N67_1Fin.map_congr' (h2.comp h1 (mapsTo_image _ _)) fun x hx => toD_eq hu (h.gap i) h.unf (hG.half hx)

/-- The path of a copy in the outward half-plane. -/
theorem out_half : (N69_4Fin.out (cpy K (low K w u g) l Ψ (α i) i) D K u q g).map (coverOut u) = wayO D K u (low K w u g) i q := by
  have h1 := (ex_cont (i := i) h).mono hG.half
  have h3 : EqOn (coverOut u ∘ chtV (low K w u g) i Ψ ∘ exchange) (toO (low K w u g) i) (way D K u (low K w u g) i q).trace := fun x hx =>
    cht_out (h.gap i) h.unf (hG.half hx)
  have h2 : ContinuousOn (coverOut u) ((chtV (low K w u g) i Ψ ∘ exchange) '' (way D K u (low K w u g) i q).trace) :=
    down_cont (N4_1.isCompact_trace _) h1 ((toO_cont h.stem.slit (h.gap i)).mono hG.half) h3
  rw [out_eq hu h hi hG.path, N67_1Fin.map_map' h1 h2]
  exact N67_1Fin.map_congr' (h2.comp h1 (mapsTo_image _ _)) h3

theorem nxt_eq (hX : ContinuousOn (coverDisk u) (fullLift K w u g).trace) :
    N69_4Fin.nxt D K u g (cpy K (low K w u g) l Ψ (α i) i) q = nxt D K u (low K w u g) i q := by
  unfold N69_4Fin.nxt pending nxt
  rw [out_disk hu h hi hG hX]

/-- **The clauses of one copy.** -/
theorem copyOk (hX : ContinuousOn (coverDisk u) (fullLift K w u g).trace) :
    N69_4Fin.CopyOk D K w u g (cpy K (low K w u g) l Ψ (α i) i) q := by
  have hf := out_facts hu h hi hG
  refine ⟨?_, ?_, hf.1, hf.2.1, out_sub hu h hi hG, ?_⟩
  · rw [run_eq hu h hi hG.path]; exact hG.done
  · rw [out_eq hu h hi hG.path]
    exact N59_2Fin.simple_map' (N4_1.isCompact_trace _) hG.simple subset_rfl ((ex_cont h).mono hG.half) ((ex_inj h).mono hG.half)
  · rw [run_eq hu h hi hG.path, nxt_eq hu h hi hG hX]; exact hG.hold

end One

/-- The junction of the shared main in terms of the paths in the outward half-plane. -/
theorem cross_iff {J : SlitJourney} {i j : Fin (J.letter.natAbs+1)} {X Y : Curve} (hij : i.val+1 = j.val)
    (e1 : (N69_4Fin.out (J.copies i) D K u q g).map (coverOut u) = X) (e2 : (N69_4Fin.out (J.copies j) D K u q' g).map (coverOut u) = Y) :
    N69_4Fin.Cross J D K w u g i j q q' ↔
      let k := dual K
      let h := (q'.first - π + π/2)*chi k
      let b := if J.orient = .right then (i.val+1 : ℕ)*period k-h else i.val*period k+h
      (∃ r ∈ Ioo 0 1, ∃ t ∈ Ioo 0 1, ∃ v z : ℝ, 0 < J.orient.sign*(z-v) ∧ (X.part r 1).join (Y.part 0 t) = linePiece v z) ∨
        (0 < b ∧ witness (low K w u g) J.orient b X Y) := by
  unfold N69_4Fin.Cross
  dsimp only
  rw [e1, e2, ← hij, Nat.add_sub_cancel]

/-- `Junct` with a name for the side. -/
theorem junct_form {a : Arrival} {s : Side} (hs : s = if a.index < 0 then .right else .left) (hJ : Junct D K u a i q q') :
    let k := dual K
    let h := (q'.first - π + π/2)*chi k
    let b := if s = .right then (i+1 : ℕ)*period k-h else i*period k+h
    (∃ r ∈ Ioo 0 1, ∃ t ∈ Ioo 0 1, ∃ v z : ℝ, 0 < s.sign*(z-v) ∧ ((wayO D K u a i q).part r 1).join ((wayO D K u a (i+1) q').part 0 t) = linePiece v z) ∨
      (0 < b ∧ witness a s b (wayO D K u a i q) (wayO D K u a (i+1) q')) := by
  subst hs; exact hJ

theorem orient_eq {J : SlitJourney} (eJ : J = jny K (low K w u g) (stm K w u g) l Ψ α) :
    J.orient = if (low K w u g).index < 0 then .right else .left := by rw [eJ]; rfl

theorem copy_eq {J : SlitJourney} (eJ : J = jny K (low K w u g) (stm K w u g) l Ψ α) (i : Fin (J.letter.natAbs+1)) :
    J.copies i = cpy K (low K w u g) l Ψ (α i.val) i.val := by subst eJ; rfl

theorem half_eq {J : SlitJourney} (eJ : J = jny K (low K w u g) (stm K w u g) l Ψ α) (hu : u ∈ H) (h : Can K w u g l Ψ α)
    {i : Fin (J.letter.natAbs+1)} (hi : i.val ≤ (low K w u g).index.natAbs) (hG : CopyGood D K u (low K w u g) i.val q) :
    (N69_4Fin.out (J.copies i) D K u q g).map (coverOut u) = wayO D K u (low K w u g) i.val q := by
  rw [copy_eq eJ]; exact out_half hu h hi hG

theorem cross_aux {J : SlitJourney} {i j : Fin (J.letter.natAbs+1)} (hij : i.val+1 = j.val) (hJ : Junct D K u (low K w u g) i.val q q')
    (e1 : (N69_4Fin.out (J.copies i) D K u q g).map (coverOut u) = wayO D K u (low K w u g) i.val q)
    (e2 : (N69_4Fin.out (J.copies j) D K u q' g).map (coverOut u) = wayO D K u (low K w u g) (i.val+1) q')
    (o : J.orient = if (low K w u g).index < 0 then .right else .left) : N69_4Fin.Cross J D K w u g i j q q' := by
  have := junct_form o hJ
  rw [cross_iff hij e1 e2]
  exact this

/-- **The junction of the shared main.** -/
theorem cross {J : SlitJourney} (eJ : J = jny K (low K w u g) (stm K w u g) l Ψ α) (hu : u ∈ H) (h : Can K w u g l Ψ α)
    {i j : Fin (J.letter.natAbs+1)} (hij : i.val+1 = j.val) (hj : j.val ≤ (low K w u g).index.natAbs)
    (hG : CopyGood D K u (low K w u g) i.val q) (hG' : CopyGood D K u (low K w u g) j.val q') (hJ : Junct D K u (low K w u g) i.val q q') :
    N69_4Fin.Cross J D K w u g i j q q' := by
  have e2 := half_eq eJ hu h hj hG'
  rw [← hij] at e2
  exact cross_aux hij hJ (half_eq eJ hu h ((Nat.le_succ _).trans (hij.le.trans hj)) hG) e2 (orient_eq eJ)

/-- **The paths in two copies meet only in a junction.** -/
theorem apart (hS : SepStep) (hu : u ∈ H) (h : Can K w u g l Ψ α) {j : ℕ} (hij : i < j) (hj : j ≤ (low K w u g).index.natAbs)
    (hG : CopyGood D K u (low K w u g) i q) (hG' : CopyGood D K u (low K w u g) j q') {z : Sph}
    (h1 : z ∈ (N69_4Fin.out (cpy K (low K w u g) l Ψ (α i) i) D K u q g).trace)
    (h2 : z ∈ (N69_4Fin.out (cpy K (low K w u g) l Ψ (α j) j) D K u q' g).trace) : z = chtV (low K w u g) i Ψ (pt 0) := by
  rw [(out_facts hu h (hij.le.trans hj) hG).2.2] at h1
  rw [(out_facts hu h hj hG').2.2] at h2
  obtain ⟨x, hx, rfl⟩ := h1
  obtain ⟨y, hy, e⟩ := h2
  have e' : chtV (low K w u g) i Ψ (exchange x) = chtV (low K w u g) j Ψ (exchange y) := e.symm
  have mx : exchange x ∈ closure half := N17_2Raw.mapsTo_exchange (hG.half hx)
  have my : exchange y ∈ closure half := N17_2Raw.mapsTo_exchange (hG'.half hy)
  have key := hS u (low K w u g) (stm K w u g) l Ψ hu h.stem h.unf i j hij hj (exchange x) mx (exchange y) my e'
  obtain ⟨v, hv, h3, h4⟩ := key
  rw [N3_2.exchange_exchange] at h3
  have h5 : v = srcV (low K w u g) j := hG'.near (Nat.zero_lt_of_lt hij) v hv y hy h3
  show chtV (low K w u g) i Ψ (exchange x) = _
  rw [h4 h5]

end IGBlueprint.Lib.N69_3Fin
