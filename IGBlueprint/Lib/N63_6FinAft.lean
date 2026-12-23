import IGBlueprint.Lib.N63_6FinAct
import IGBlueprint.Lib.N62_8FinStDet

/-!
# Node 63.6: after the landing beyond the far corner

`Rest`: the restarted stage at a landing. `rest_of`: it exists on the carrier of the restarts. `Pair.after`: all points of the first
path, also after the landing, correspond to points of the second path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N27_4Fin (zipMap)
open IGBlueprint.Lib.N62_8Fin (Reads later later_rst later_reg)
open IGBlueprint.Lib.StrongMarkov (cl cl_mem segment_eq_part)
open QuantumZipper (Hbar)

variable {k r s : ℝ} {φ θ φ' θ' : ℂ → ℂ} {w w' : Word} {a a' b b' : Stage} {f f' g : HField} {V : Set (Word × (Curve × HField))}
  {τ τ' : ℝ≥0} {x x' : ℝ}

/-- The restarted stage at a landing. -/
structure Rest (k : ℝ) (V : Set (Word × (Curve × HField))) (w : Word) (a : Stage) (g : HField) (τ : ℝ≥0) (b : Stage) : Prop where
  reg : Reg (a.reword w τ) b
  life : b.life = ⊤
  tip : ∀ s, zipMap a τ (b.η s) = a.η (τ+s)
  mem : (a.reword w τ, (b.path, a.active k g τ)) ∈ V
  ord : (a.reword w τ).ordered
  reads : Reads k (a.reword w τ) (a.active k g τ)

theorem rest_of {E : Set (Word × (Curve × HField))} (hEV : E ⊆ V) (hE1 : ∀ p ∈ E, p.1.ordered) (hE2 : ∀ p ∈ E, Reads k p.1 p.2.2)
    (hp : (w,(a,g)) ∈ restartCarrier k E) (hX : Reg w a) (hl : a.life = ⊤) {e : Side} {v : ℝ} (ht : a.landingEnd w e v τ) :
    ∃ b, Rest k V w a g τ b := by
  have hm := restartCarrier_landing hp ht
  obtain ⟨ha, hT⟩ := hp
  obtain ⟨ht0, htL, j, hj⟩ := N4_6BoundaryFamily.exists_landing_stop_index (generated_of_mem ha) ht
  have he : landingCode (j.1:ℝ).toNNReal j.2 a = τ := (landingCode_eq ha.1.1.2.2 _ _).trans hj
  have hG := hT j
  rw [he] at hG
  have hG := (hG ht0 htL).1
  have R := later_rst hX hG ht0 htL
  have ho := hE1 _ hm
  have h1 : ∀ s, zipMap a τ ((later a w τ).η s) = a.η (τ+s) := fun s => by
    unfold zipMap
    rw [N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift s]; rfl
  have hpath := N4_6Lifted.liftedFuture_eq R.ga R.gb R.Wa R.Wb R.a0 R.b0 ht0 htL R.life R.shift
  refine ⟨later a w τ, later_reg hX hG ht0 htL ho fun s _ t _ hst => ?_, ?_, h1, hEV (by rw [← hpath]; exact hm), ho, hE2 _ hm⟩
  · have h2 : a.η (τ+s) = a.η (τ+t) := by
      have h3 : (later a w τ).η s = (later a w τ).η t := hst
      rw [← h1, ← h1, h3]
    exact add_left_cancel (hX.inj (by rw [mem_setOf_eq, hl]; exact le_top) (by rw [mem_setOf_eq, hl]; exact le_top) h2)
  · rw [R.life, hl]; exact ENNReal.top_sub_coe

theorem scale_sym {l : ℝ} (hl : 0 < l) : Sym (fun u => (l:ℂ)*u) (fun _ => (Real.log l : ℂ)) where
  hol := by fun_prop
  inj := fun z _ y _ h => mul_left_cancel₀ (ofReal_ne_zero.2 hl.ne') h
  zero := mul_zero _
  maps := fun z hz => by
    show 0 < ((l:ℂ)*z).im
    rw [im_ofReal_mul]; exact mul_pos hl hz.1
  thol := differentiableOn_const _
  texp := fun z _ => by
    rw [← ofReal_exp, Real.exp_log hl, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  treal := fun n => by
    rcases n with _ | n
    · simp
    · rw [iteratedDeriv_const]; simp

namespace Pair

variable (P : Pair k r s φ θ φ' θ' w w' a a' f f' V τ τ' x x')
include P

/-- **All points of the first path correspond to points of the second.** -/
theorem after (hk : 0 < k) (R : Rest k V w a (targetField k (-r) f) τ b) (R' : Rest k V w' a' (targetField k (-s) f') τ' b') (t : ℝ≥0) :
    ∃ v ∈ ball (0:ℂ) 1, 0 ≤ v.im ∧ φ v = tm r (a.η t) ∧ ∃ t', φ' v = tm s (a'.η t') := by
  have T := P.two
  rcases le_total t τ with ht | ht
  · obtain ⟨v, hv, h0, h1, u', hu', h2⟩ := P.same.fwd t ht
    exact ⟨v, hv, h0, h1.symm, u', h2.symm⟩
  obtain ⟨q, rfl⟩ : ∃ q, t = τ + q := ⟨t - τ, (add_tsub_cancel_of_le ht).symm⟩
  obtain ⟨l, hl, hs⟩ := P.scale
  have hact := P.active hl hs
  have hbar := eta_bar R.reg q
  obtain ⟨v, hv, h0, h1, h2⟩ := P.val hbar
  refine ⟨v, hv, h0, by rw [h1, R.tip], ?_⟩
  suffices h : ∃ t', b'.η t' = l * b.η q by
    obtain ⟨t', h3⟩ := h
    refine ⟨τ'+t', ?_⟩
    rw [← R'.tip, h3, hs _ hbar, P.jp_eq hv h1, tm_ti T.spos h2]
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ≥0)) (b := q)).exists_bound_of_continuousOn R.reg.cont.continuousOn
    obtain ⟨ρ, hρ, hCρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ C ≤ ρ/2 := ⟨2*max C 1, by positivity, by linarith [le_max_left C 1]⟩
    have hlρ : 0 < l*ρ := mul_pos hl hρ
    have hρC : (ρ:ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    have S1 := scale_sym hρ
    have S2 := scale_sym hlρ
    have hcap : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
    have hF : coordField (hCap 1) (fun u => (ρ:ℂ)*u) (fun _ => ((Real.log ρ : ℝ):ℂ).im) (chi k) (a.active k (targetField k (-r) f) τ) =
        coordField (hCap 1) (fun u => ((l*ρ:ℝ):ℂ)*u) (fun _ => ((Real.log (l*ρ) : ℝ):ℂ).im) (chi k) (a'.active k (targetField k (-s) f') τ') := by
      have hlC : (l:ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
      rw [hact]
      simp only [ofReal_im]
      exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) (chi k) (by fun_prop)
        (fun z _ y _ he => mul_left_cancel₀ hlC he) (fun z hz => (by
          show 0 < ((l:ℂ)*z).im
          rw [im_ofReal_mul]; exact mul_pos hl hz)) continuousOn_const (by fun_prop) (fun z _ y _ he => mul_left_cancel₀ hρC he)
        (by rw [hcap]; exact S1.maps) continuousOn_const (fun z _ => by
          show (l:ℂ)*((ρ:ℂ)*z) = ((l*ρ:ℝ):ℂ)*z
          push_cast; ring) (fun z _ => add_zero _) _
    have hfol := T.fol _ R.mem _ R'.mem _ _ _ _ S1 S2 hF (by
      intro u hu h3 h4
      show (a.reword w τ).heights k _ = (a'.reword w' τ').heights k _
      have e : (((l*ρ:ℝ):ℂ)*(u:ℂ)).re = l*((ρ:ℂ)*(u:ℂ)).re := by
        rw [← ofReal_mul, ← ofReal_mul, ofReal_re, ofReal_re]; ring
      have h4' : (((l*ρ:ℝ):ℂ)*(u:ℂ)).re ∉ (a'.reword w' τ').marks := h4
      rw [e] at h4' ⊢
      exact scale_heights hk hl R.ord R'.ord R.reads R'.reads hact h3 h4') (1/2) ⟨by norm_num, by norm_num⟩
    have hTI := cl_mem b q
    have hpart := segment_eq_part R.reg.gen R.life q
    obtain ⟨d, hd1, -, hd2, T', hT', hd3⟩ := hfol (cl b q) hTI (by
      show b.path.run '' Icc 0 (cl b q) ⊆ _
      rw [← N15_1.trace_part _ le_rfl hTI.1 hTI.2, ← hpart]
      intro p hp
      have hg : p ≠ pole := by
        rintro rfl
        rcases (zero_le : (0:ℝ≥0) ≤ q).eq_or_lt with h0 | h0
        · rw [← h0, StrongMarkov.segment_zero R.reg.gen] at hp
          have h5 : pole ∈ (Curve.const (pt 0)).trace := hp
          rw [DefectA06.trace_const] at h5
          exact OnePoint.infty_ne_coe _ h5
        · exact (R.reg.geo h0 (by rw [R.life]; exact le_top)).fin hp
      induction p using OnePoint.rec with
      | infty => exact absurd rfl hg
      | coe z =>
        obtain ⟨u, hu, rfl⟩ := (seg_trace R.reg q).1 hp
        refine ⟨b.η u / ρ, ⟨?_, ?_⟩, ?_⟩
        · rw [div_ofReal_im]
          exact div_nonneg (eta_bar R.reg u) hρ.le
        · rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_le_iff₀ hρ]
          linarith [hC u ⟨zero_le, hu⟩]
        · show pt ((ρ:ℂ)*(b.η u / ρ)) = pt (b.η u)
          rw [mul_div_cancel₀ _ hρC])
    have hKc : IsCompact (pt '' hd (1/2)) := (hd_compact _).image OnePoint.continuous_coe
    have tr : ∀ {L Θ : ℂ → ℂ}, Sym L Θ → (d.map (lft L)).trace = lft L '' d.trace := fun hL =>
      N4_1.trace_map_compact hKc hd1 (lft_cont hL.hol.continuousOn (by norm_num))
    have h3 := (seg_trace R.reg q).2 ⟨q, le_rfl, rfl⟩
    rw [hpart, ← hd2, tr S1] at h3
    obtain ⟨y, hy, h4⟩ := h3
    obtain ⟨z, hz, rfl⟩ := hd1 hy
    have h5 : (ρ:ℂ)*z = b.η q := OnePoint.coe_injective h4
    have h6 : pt (((l*ρ:ℝ):ℂ)*z) ∈ b'.path.trace := by
      have h7 : pt (((l*ρ:ℝ):ℂ)*z) ∈ (b'.path.part 0 T').trace := by rw [← hd3, tr S2]; exact ⟨_, hy, rfl⟩
      rw [N15_1.trace_part _ le_rfl hT'.1 hT'.2] at h7
      obtain ⟨y, hy, h8⟩ := h7
      exact ⟨y, ⟨hy.1, hy.2.trans hT'.2⟩, h8⟩
    obtain ⟨t', h7⟩ := (path_time R'.reg R'.life).1 h6
    exact ⟨t', by rw [h7, ← h5]; push_cast; ring⟩

end Pair

end IGBlueprint.Lib.N63_6Fin
