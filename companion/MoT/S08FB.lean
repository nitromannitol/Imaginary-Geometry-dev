import MoT.S08FA
import MoT.S05M2

/-!
# Piece 8f, part B: a chart is recovered from the future curve and the force

The data `q = (e, V)`: a path `e` on `[0, 1]` (the future curve up to the closing time) and a point `V` (the force). `O` is the current domain (the
disk or the half-plane) and `β V n` a sequence of points of `O` which goes to `V`.
`Good O β e V F`: `F` maps the strip conformally onto the component of `O` minus the path which has `V` at the end `+∞`; the cut is at zero; just
before the closing time the path runs one side of the strip, to `-∞`, and nothing else in the strip is close to it.
`rd O β q n` is a chart built from `q` alone: the Riemann map from `β V n`, the two ends as limits, the cut as a supremum over rational points.
`recover`: `rd O β (e, V) n = F` on the strip for all large `n`; `rdInv` is the inverse map.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Real NNReal Classical

namespace MoT.S08F
open Anc8 S08E S05M2

/-- The path and the force. -/
abbrev Par := C(ℝ≥0, ℂ) × ℂ

/-- The times `1 - 1/(m+2)`. -/
def sm (m : ℕ) : ℝ≥0 := 1 - 1 / ((m : ℝ≥0) + 2)

theorem sm_lt (m : ℕ) : sm m < 1 := tsub_lt_self one_pos (by positivity)

theorem sm_tendsto : Tendsto sm atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall sm_lt⟩
  have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ≥0) + 2)) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun m => ?_
    simp only [Function.comp_apply]; push_cast; ring
  have h2 := (tendsto_const_nhds (x := (1 : ℝ≥0))).sub h1
  rwa [tsub_zero] at h2

section Def
variable (O : Set ℂ) (β : ℂ → ℕ → ℂ) (q : Par) (n : ℕ)

/-- The domain minus the path. -/
def off : Window := win (O ∩ (q.1 '' Icc 0 1)ᶜ)

/-- The `i`-th point of a dense sequence is in the component and close to the path at the time `sm m`. -/
def Close (m j i : ℕ) : Prop :=
  denseSeq ℂ i ∈ points (cpt (off O q) (β q.2 n)) ∧ dist (denseSeq ℂ i) (q.1 (sm m)) < 1 / ((j : ℝ) + 1)

theorem exists_ix (m j : ℕ) : ∃ i, Close O β q n m j i ∨ ∀ i', ¬ Close O β q n m j i' := by
  by_cases h : ∃ i, Close O β q n m j i
  · exact ⟨h.choose, Or.inl h.choose_spec⟩
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

/-- The first such point. -/
def apx (m j : ℕ) : ℂ := denseSeq ℂ (Nat.find (exists_ix O β q n m j))

/-- The point of the circle at the end `+∞`. -/
def endP : ℂ := limUnder atTop fun k => rinv (off O q) (β q.2 n) (β q.2 k)

/-- The point of the circle at the end `-∞`. -/
def endQ : ℂ := limUnder atTop fun m => limUnder atTop fun j => rinv (off O q) (β q.2 n) (apx O β q n m j)

/-- The chart, up to a translation. -/
def pre (z : ℂ) : ℂ := rmap (off O q) (β q.2 n) (mb (endP O β q n) (endQ O β q n) (Complex.exp z))

/-- A boundary point with real coordinate `x` goes into the open domain. -/
def Inner (x : ℝ) : Prop :=
  (limUnder atTop fun j : ℕ => pre O β q n (x + ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) ∈ O ∨
    (limUnder atTop fun j : ℕ => pre O β q n (x + ((π - 1 / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I)) ∈ O

/-- The position of the cut. -/
def cutAt : ℝ := (⨆ x : ℚ, if Inner O β q n x then ((x : ℝ) : EReal) else ⊥).toReal

/-- **The chart read from the path and the force.** -/
def rd (z : ℂ) : ℂ := pre O β q n (z + cutAt O β q n)

/-- Its inverse. -/
def rdInv (w : ℂ) : ℂ :=
  Complex.log (mbInv (endP O β q n) (endQ O β q n) (rinv (off O q) (β q.2 n) w)) - cutAt O β q n

end Def

/-- The chart `F` belongs to the path `e` and the force `V`, with the cut at zero. -/
structure Good (O : Set ℂ) (β : ℂ → ℕ → ℂ) (e : ℝ≥0 → ℂ) (V : ℂ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F S
  inj : InjOn F S
  comp : IsComp (O \ e '' Icc 0 1) (F '' S)
  base : ∀ᶠ n in atTop, β V n ∈ F '' S
  lim : Tendsto (β V) atTop (𝓝 V)
  pos : ∀ 𝒰 : Ultrafilter ℂ, S ∈ 𝒰 → Tendsto F 𝒰 (𝓝 V) → (𝒰 : Filter ℂ) ≤ endPos
  right : ∀ X : ℝ, 0 < X → ∀ y : ℝ, y = 0 ∨ y = π → ∃ ζ, ζ ∉ O ∧ Tendsto F (edge X y) (𝓝 ζ)
  left : ∀ X : ℝ, X < 0 → ∃ y : ℝ, (y = 0 ∨ y = π) ∧ ∃ ζ ∈ O, Tendsto F (edge X y) (𝓝 ζ)
  close : ∃ s₀ < 1, ∃ (X : ℝ≥0 → ℝ) (y : ℝ), (y = 0 ∨ y = π) ∧ Tendsto X (𝓝[<] 1) atBot ∧ ∀ s ∈ Ioo s₀ 1,
    Tendsto F (edge (X s) y) (𝓝 (e s)) ∧ ∀ 𝒰 : Ultrafilter ℂ, S ∈ 𝒰 → Tendsto F 𝒰 (𝓝 (e s)) → (𝒰 : Filter ℂ) ≤ edge (X s) y

theorem low_seq (x : ℝ) : Tendsto (fun j : ℕ => (x : ℂ) + ((1 / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (edge x 0) := by
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => ?_⟩
  · exact tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const _)
  · have h2 : 1 / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h3 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    rw [mem_S]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    exact ⟨h3, by linarith [Real.pi_gt_three]⟩

theorem up_seq (x : ℝ) : Tendsto (fun j : ℕ => (x : ℂ) + ((π - 1 / ((j : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (edge x π) := by
  have h1 := (tendsto_const_nhds (x := π)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h1
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => ?_⟩
  · exact tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const _)
  · have h2 : 1 / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h3 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    rw [mem_S]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    exact ⟨by linarith [Real.pi_gt_three], by linarith⟩

section Recover
variable {O : Set ℂ} {β : ℂ → ℕ → ℂ} {e : C(ℝ≥0, ℂ)} {V : ℂ} {F : ℂ → ℂ} (hO : IsOpen O) (hne : O ≠ univ) (G : Good O β e V F)
  {n : ℕ} (hn : β V n ∈ F '' S)

include hO in
theorem points_off : points (off O (e, V)) = O \ e '' Icc 0 1 := by
  have h1 : IsClosed (e '' Icc 0 1) := (isCompact_Icc.image e.continuous).isClosed
  exact (hO.inter h1.isOpen_compl).interior_eq

include hO G hn in
theorem cpt_off : points (cpt (off O (e, V)) (β V n)) = F '' S := by
  obtain ⟨z, hz, he⟩ := G.comp
  show connectedComponentIn (points (off O (e, V))) (β V n) = _
  rw [points_off hO, he]
  exact (connectedComponentIn_eq (he ▸ hn)).symm

include hO hne G hn in
theorem disky : Disky (off O (e, V)) (β V n) := by
  have h1 := cpt_off hO G hn
  have h2 : F '' S ⊆ O \ e '' Icc 0 1 := by
    obtain ⟨z, hz, he⟩ := G.comp; rw [he]; exact connectedComponentIn_subset _ _
  refine ⟨by rw [points_off hO]; exact h2 hn, ?_, ?_⟩
  · rw [h1]
    refine InteractingSLE.isSimplyConnected_of_isConformalBijection isOpen_S ⟨G.diff, G.inj.bijOn_image⟩ ?_
    have := convex_S.contractibleSpace (E := ℂ) ⟨_, mid_mem 0⟩
    exact SimplyConnectedSpace.ofContractible _
  · rw [h1]
    exact fun h => hne (univ_subset_iff.1 (h ▸ h2.trans sdiff_subset))

/-- The preimage under the chart. -/
def back (F : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn F S

theorem back_spec {w : ℂ} (hw : w ∈ F '' S) : back F w ∈ S ∧ F (back F w) = w :=
  ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩

/-- Points whose images converge converge, if ultrafilters do. -/
theorem back_tendsto {ι : Type*} {l : Filter ι} {w : ι → ℂ} (hw : ∀ᶠ i in l, w i ∈ F '' S) {c : ℂ} (hc : Tendsto w l (𝓝 c)) {𝓛 : Filter ℂ}
    (h : ∀ 𝒰 : Ultrafilter ℂ, S ∈ 𝒰 → Tendsto F 𝒰 (𝓝 c) → (𝒰 : Filter ℂ) ≤ 𝓛) : Tendsto (fun i => back F (w i)) l 𝓛 := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒱 h𝒱 => ?_
  have h1 : ∀ᶠ i in (𝒱 : Filter ι), w i ∈ F '' S := h𝒱 hw
  refine h (𝒱.map fun i => back F (w i)) ?_ ?_
  · exact h1.mono fun i hi => (back_spec hi).1
  · show Tendsto F (Filter.map _ (𝒱 : Filter ι)) _
    rw [tendsto_map'_iff]
    exact (hc.mono_left h𝒱).congr' (h1.mono fun i hi => (back_spec hi).2.symm)

include hO hne G in
/-- **The chart is recovered.** -/
theorem recover_at (hn : β V n ∈ F '' S) : ∀ z ∈ S, rd O β (e, V) n z = F z ∧ rdInv O β (e, V) n (F z) = z := by
  have hD := disky hO hne G hn
  have hA := cpt_off hO G hn
  obtain ⟨hr1, hr2, hr3⟩ := rinv_spec hD
  rw [hA] at hr1 hr3
  set g := rinv (off O (e, V)) (β V n) with hg
  set f := rmap (off O (e, V)) (β V n) with hf
  have hFb : IsConformalBijection F S (F '' S) := ⟨G.diff, G.inj.bijOn_image⟩
  obtain ⟨p, q, m, hp, hq, hpq, hμ⟩ := exists_mb (InteractingSLE.isConformalBijection_comp hr1 hFb)
  have hμ' : ∀ z ∈ S, g (F z) = mb p q (Complex.exp (z - m)) := hμ
  have hexp : ∀ z : ℂ, ‖Complex.exp (z - m)‖ = Real.exp (z.re - m) := fun z => by rw [Complex.norm_exp]; simp
  -- the opening end
  have hP : endP O β (e, V) n = p := by
    refine Tendsto.limUnder_eq ?_
    have h1 : Tendsto (fun k => back F (β V k)) atTop endPos := back_tendsto G.base G.lim G.pos
    have h2 : Tendsto (fun z : ℂ => mb p q (Complex.exp (z - m))) endPos (𝓝 p) := by
      refine mb_inf.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
      simp only [hexp]
      refine Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-m) ?_)
      exact tendsto_comap.mono_left inf_le_left
    refine (h2.comp h1).congr' (G.base.mono fun k hk => ?_)
    have h3 := hμ' _ (back_spec hk).1
    rw [(back_spec hk).2] at h3
    exact h3.symm
  -- the closing end
  have hQ : endQ O β (e, V) n = q := by
    obtain ⟨s₀, hs₀, X, y, hy, hX, hcl⟩ := G.close
    have hy0 : ∀ x : ℝ, 0 ≤ (Complex.exp ((x : ℂ) + y * Complex.I - m)).im := fun x => by
      rw [Complex.exp_im]
      have h0 : Real.sin ((x : ℂ) + y * Complex.I - m).im = 0 := by
        rcases hy with rfl | rfl <;> simp
      rw [h0, mul_zero]
    have hev : ∀ᶠ k in atTop, sm k ∈ Ioo s₀ 1 := sm_tendsto.eventually (Ioo_mem_nhdsLT hs₀)
    refine Tendsto.limUnder_eq ?_
    have h1 : Tendsto (fun k => mb p q (Complex.exp ((X (sm k) : ℂ) + y * Complex.I - m))) atTop (𝓝 q) := by
      have h2 := mb_cont hp hq hpq (u := 0) le_rfl
      rw [ContinuousAt, mb_zero hp hq hpq] at h2
      refine h2.comp (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
      simp only [hexp]
      refine Real.tendsto_exp_atBot.comp ?_
      have h3 := tendsto_atBot_add_const_right _ (-m) (hX.comp sm_tendsto)
      refine h3.congr fun k => ?_
      simp [sub_eq_add_neg]
    refine h1.congr' (hev.mono fun k hk => (Tendsto.limUnder_eq ?_).symm)
    obtain ⟨h2, h3⟩ := hcl _ hk
    -- points of the dense sequence close to the path
    have h4 : ∀ j, ∃ i, Close O β (e, V) n k j i := fun j => by
      have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      have := neBot_edge (X (sm k)) hy
      obtain ⟨z, hz1, hz2⟩ := ((h2.eventually (ball_mem_nhds _ hj)).and (S_mem_edge (X (sm k)) y)).exists
      have hAo : IsOpen (F '' S) := QuantumZipper.CA.isOpen_image_of_injOn' isOpen_S G.diff G.inj
      obtain ⟨i, hi⟩ := (denseRange_denseSeq ℂ).exists_mem_open (hAo.inter isOpen_ball) ⟨F z, mem_image_of_mem F hz2, hz1⟩
      exact ⟨i, by show _ ∈ points (cpt (off O (e, V)) (β V n)); rw [hA]; exact hi.1, hi.2⟩
    have h5 : ∀ j, apx O β (e, V) n k j ∈ F '' S ∧ dist (apx O β (e, V) n k j) (e (sm k)) < 1 / ((j : ℝ) + 1) := fun j => by
      rcases Nat.find_spec (exists_ix O β (e, V) n k j) with h | h
      · refine ⟨?_, h.2⟩
        have h6 : _ ∈ points (cpt (off O (e, V)) (β V n)) := h.1
        rwa [hA] at h6
      · exact absurd (h4 j) (not_exists.2 h)
    have h6 : Tendsto (apx O β (e, V) n k) atTop (𝓝 (e (sm k))) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => (h5 j).2.le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have h7 := back_tendsto (F := F) (Eventually.of_forall fun j => (h5 j).1) h6 h3
    have h8 : Tendsto (fun z : ℂ => mb p q (Complex.exp (z - m))) (edge (X (sm k)) y) (𝓝 (mb p q (Complex.exp ((X (sm k) : ℂ) + y * Complex.I - m)))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (mb_cont hp hq hpq (hy0 _)).tendsto.comp ((Complex.continuous_exp.comp (continuous_sub_right _)).tendsto _)
    refine (h8.comp h7).congr fun j => ?_
    have h9 := hμ' _ (back_spec (h5 j).1).1
    rw [(back_spec (h5 j).1).2] at h9
    exact h9.symm
  -- the chart up to a translation
  have hpre : ∀ z ∈ S, pre O β (e, V) n z = F (z + m) := fun z hz => by
    have h1 := hμ' _ (sub_mem_S m hz)
    rw [add_sub_cancel_right] at h1
    show f (mb (endP O β (e, V) n) (endQ O β (e, V) n) (Complex.exp z)) = _
    rw [hP, hQ, ← h1]
    exact hr3 _ (mem_image_of_mem F (sub_mem_S m hz))
  -- the cut
  have hside : ∀ (x y : ℝ) (w : ℕ → ℝ) (ζ : ℂ), Tendsto (fun j => (x : ℂ) + (w j : ℂ) * Complex.I) atTop (edge x y) →
      Tendsto F (edge (x + m) y) (𝓝 ζ) → limUnder atTop (fun j => pre O β (e, V) n (x + (w j : ℂ) * Complex.I)) = ζ := by
    intro x y w ζ h1 h2
    refine Tendsto.limUnder_eq ?_
    have h3 : Tendsto (fun z : ℂ => z + m) (edge x y) (edge (x + m) y) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, (S_mem_edge x y : _ ∈ _) |> fun h => mem_of_superset h fun z hz => sub_mem_S m hz⟩
      have h4 : ((x + m : ℝ) : ℂ) + y * Complex.I = (x : ℂ) + y * Complex.I + m := by push_cast; ring
      rw [h4]
      exact ((continuous_id.add (continuous_const (y := (m : ℂ)))).tendsto _).mono_left nhdsWithin_le_nhds
    refine ((h2.comp h3).comp h1).congr' ?_
    filter_upwards [h1.eventually (S_mem_edge x y)] with j hj
    exact (hpre _ hj).symm
  have hin : ∀ x : ℝ, x + m < 0 → Inner O β (e, V) n x := fun x hx => by
    obtain ⟨y, hy | hy, ζ, hζ, h1⟩ := G.left _ hx
    · exact Or.inl (by rw [hside x 0 _ ζ (low_seq x) (hy ▸ h1)]; exact hζ)
    · exact Or.inr (by rw [hside x π _ ζ (up_seq x) (hy ▸ h1)]; exact hζ)
  have hout : ∀ x : ℝ, 0 < x + m → ¬ Inner O β (e, V) n x := fun x hx h => by
    obtain ⟨ζ, hζ, h1⟩ := G.right _ hx 0 (Or.inl rfl)
    obtain ⟨ζ', hζ', h1'⟩ := G.right _ hx π (Or.inr rfl)
    rcases h with h | h
    · rw [hside x 0 _ ζ (low_seq x) h1] at h; exact hζ h
    · rw [hside x π _ ζ' (up_seq x) h1'] at h; exact hζ' h
  have hcut : cutAt O β (e, V) n = -m := by
    have h1 : (⨆ x : ℚ, if Inner O β (e, V) n x then ((x : ℝ) : EReal) else ⊥) = ((-m : ℝ) : EReal) := by
      refine le_antisymm (iSup_le fun x => ?_) (le_of_forall_lt fun c hc => ?_)
      · split_ifs with h
        · refine EReal.coe_le_coe_iff.2 ?_
          by_contra! h2
          exact hout x (by linarith) h
        · exact bot_le
      · obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_rat_btwn.1 hc
        have h2 : (x : ℝ) < -m := EReal.coe_lt_coe_iff.1 hx2
        refine hx1.trans_le (le_iSup_of_le x ?_)
        rw [ite_eq_left (hin x (by linarith))]
    rw [cutAt, h1, EReal.toReal_coe]
  intro z hz
  have hzm : z + ((-m : ℝ) : ℂ) ∈ S := sub_mem_S _ hz
  constructor
  · rw [rd, hcut, hpre _ hzm]
    congr 1; push_cast; ring
  · have h1 : 0 < (Complex.exp (z - m)).im := by
      rw [sub_eq_add_neg, ← Complex.ofReal_neg]; exact exp_im hzm
    show Complex.log (mbInv (endP O β (e, V) n) (endQ O β (e, V) n) (g (F z))) - cutAt O β (e, V) n = z
    rw [hP, hQ, hcut, hμ' z hz, mbInv_mb hp hq hpq h1.le, sub_eq_add_neg z, ← Complex.ofReal_neg, log_exp_S hzm]
    push_cast; ring

end Recover
end MoT.S08F
