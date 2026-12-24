import IGBlueprint.Lib.N77_4Match
import IGBlueprint.Lib.N77_4Swap
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-! # 77.4, first half: the exchange when the middle arc is a chart image

The middle of the first path may run along the flanks of its ribbon. It is then a chart image of a
curve in the closed half plane, so it is a limit of curves in the open disk, and its lift stays in
the closure of one lifted copy of the disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_4Flank

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N77_4Swap

/-- Lifts through `exp` of `F` along paths in the closed half plane from `0`, all with the same
value at `0`, stay in the closures of parts of the preimage of `W` which hang on one set `T`. -/
theorem lift_closure {F : ℂ → ℂ} {W : Set ℂ} (hW0 : (0:ℂ) ∉ W)
    (hFh : ContinuousOn F {w : ℂ | 0 < w.im}) (hFW : MapsTo F {w : ℂ | 0 < w.im} W)
    (h0c : ContinuousWithinAt F {w : ℂ | 0 ≤ w.im} 0) {z0 : ℂ} (hz0 : Complex.exp z0 = F 0) :
    ∃ T : Set ℂ, T.Nonempty ∧ IsPreconnected T ∧ T ⊆ Complex.exp ⁻¹' W ∧
      ∀ (S : Set ℝ), S.OrdConnected → 0 ∈ S → S ⊆ Ici 0 → ∀ p g : ℝ → ℂ, ContinuousOn p S → p 0 = 0 →
        (∀ v ∈ S, 0 ≤ (p v).im) → (∀ v ∈ S, ContinuousWithinAt F {w : ℂ | 0 ≤ w.im} (p v)) →
        ContinuousOn g S → (∀ v ∈ S, Complex.exp (g v) = F (p v)) → g 0 = z0 →
        ∃ K : Set ℂ, IsPreconnected (T ∪ K) ∧ K ⊆ Complex.exp ⁻¹' W ∧ ∀ v ∈ S, g v ∈ closure K := by
  have hF0 : F 0 ≠ 0 := hz0 ▸ Complex.exp_ne_zero _
  set L : ℂ → ℂ := fun w => z0 + Complex.log (w / F 0) with hL
  have hLe : ∀ w : ℂ, w ≠ 0 → Complex.exp (L w) = w := by
    intro w hw
    rw [hL]; simp only
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hw hF0), hz0, mul_div_cancel₀ _ hF0]
  have hW' : ∀ w ∈ W, w ≠ 0 := fun w hw e => hW0 (e ▸ hw)
  obtain ⟨r, hr, hnear⟩ : ∃ r > 0, ∀ w : ℂ, 0 ≤ w.im → ‖w‖ < r → ‖F w / F 0 - 1‖ < 1 := by
    have h : ContinuousWithinAt (fun w => F w / F 0) {w : ℂ | 0 ≤ w.im} 0 := h0c.div_const _
    obtain ⟨r, hr, h'⟩ := Metric.continuousWithinAt_iff.1 h 1 one_pos
    refine ⟨r, hr, fun w hw hwr => ?_⟩
    have := h' hw (by rwa [dist_zero_right])
    rwa [div_self hF0, dist_eq_norm] at this
  have hslit : ∀ z : ℂ, ‖z - 1‖ < 1 → z ∈ Complex.slitPlane := by
    intro z hz
    refine Or.inl ?_
    have h1 := (Complex.abs_re_le_norm (z - 1)).trans_lt hz
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith [(abs_lt.1 h1).1]
  set N : Set ℂ := {w : ℂ | 0 < w.im} ∩ ball 0 r with hN
  have hNc : IsPreconnected N := ((convex_halfSpace_im_gt 0).inter (convex_ball 0 r)).isPreconnected
  set T : Set ℂ := (fun w => L (F w)) '' N with hT
  have hTc : IsPreconnected T := by
    refine hNc.image _ (ContinuousOn.add continuousOn_const (ContinuousOn.clog
      ((hFh.mono inter_subset_left).div_const _) fun w hw => hslit _ ?_))
    exact hnear w (le_of_lt hw.1) (by simpa using hw.2)
  have hTW : T ⊆ Complex.exp ⁻¹' W := by
    rintro _ ⟨w, hw, rfl⟩
    show Complex.exp (L (F w)) ∈ W
    rw [hLe _ (hW' _ (hFW hw.1))]; exact hFW hw.1
  have hTn : T.Nonempty := by
    refine ⟨_, ((r / 2 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, rfl⟩
    · show 0 < (((r / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using hr
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
  refine ⟨T, hTn, hTc, hTW, fun S hS h0S hS0 p g hp hp0 hpim hFp hg hge hg0 => ?_⟩
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS.isPreconnected
  have hmim : ∀ x : unitInterval × S, 0 ≤ (p x.2 + ((x.1:ℝ):ℂ) * Complex.I).im := by
    intro x
    have h := hpim x.2 x.2.2
    simp [Complex.add_im, Complex.mul_im]
    linarith [x.1.2.1]
  have hmpos : ∀ x : unitInterval × S, 0 < (x.1:ℝ) → 0 < (p x.2 + ((x.1:ℝ):ℂ) * Complex.I).im := by
    intro x hx
    have h := hpim x.2 x.2.2
    simp [Complex.add_im, Complex.mul_im]
    linarith
  have hpc : Continuous fun x : unitInterval × S => p x.2 :=
    (continuousOn_iff_continuous_restrict.1 hp).comp continuous_snd
  have hm : Continuous fun x : unitInterval × S => p x.2 + ((x.1:ℝ):ℂ) * Complex.I :=
    hpc.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const)
  have hH : Continuous fun x : unitInterval × S => F (p x.2 + ((x.1:ℝ):ℂ) * Complex.I) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hw : ContinuousWithinAt F {w : ℂ | 0 ≤ w.im} (p x.2 + ((x.1:ℝ):ℂ) * Complex.I) := by
      rcases x.1.2.1.lt_or_eq with h | h
      · have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
        exact (hFh.continuousAt (ho.mem_nhds (hmpos x h))).continuousWithinAt
      · rw [← h]; simpa using hFp x.2 x.2.2
    exact hw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hm.continuousAt, Eventually.of_forall hmim⟩)
  have hne : ∀ x : unitInterval × S, F (p x.2 + ((x.1:ℝ):ℂ) * Complex.I) ≠ 0 := by
    intro x
    rcases x.1.2.1.lt_or_eq with h | h
    · exact hW' _ (hFW (hmpos x h))
    · rw [← h]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      rw [← hge x.2 x.2.2]; exact Complex.exp_ne_zero _
  let H : C(unitInterval × S, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨_, hne x⟩, hH.subtype_mk _⟩
  let f : C(S, ℂ) := ⟨fun v => g v, continuousOn_iff_continuous_restrict.1 hg⟩
  have H0 : ∀ v : S, H (0, v) = (⟨_, Complex.exp_ne_zero (f v)⟩ : {z : ℂ // z ≠ 0}) := by
    intro v
    apply Subtype.ext
    show F (p v + (((0 : unitInterval):ℝ):ℂ) * Complex.I) = Complex.exp (g v)
    simp [hge v v.2]
  let G := Complex.isCoveringMap_exp.liftHomotopy H f H0
  have hGe : ∀ x : unitInterval × S, Complex.exp (G x) = F (p x.2 + ((x.1:ℝ):ℂ) * Complex.I) := by
    intro x
    have h := congr_fun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f H0) x
    exact congrArg Subtype.val h
  have hG0 : ∀ v : S, G (0, v) = g v := fun v => Complex.isCoveringMap_exp.liftHomotopy_zero H f H0 v
  set I0 : Set unitInterval := Ioi 0 with hI0
  set K : Set ℂ := G '' (I0 ×ˢ univ) with hK
  have hKc : IsPreconnected K :=
    (isPreconnected_Ioi.prod isPreconnected_univ).image _ G.continuous.continuousOn
  have hKW : K ⊆ Complex.exp ⁻¹' W := by
    rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
    show Complex.exp (G x) ∈ W
    rw [hGe x]; exact hFW (hmpos x hx)
  have hmeet : (T ∩ K).Nonempty := by
    set t0 : ℝ := min (r/2) 1 with ht0
    have t0p : 0 < t0 := lt_min (half_pos hr) one_pos
    have t01 : t0 ≤ 1 := min_le_right _ _
    have t0r : t0 < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hI : ∀ τ ∈ Icc (0:ℝ) t0, τ ∈ Icc (0:ℝ) 1 := fun τ h => ⟨h.1, h.2.trans t01⟩
    set z : S := ⟨0, h0S⟩ with hz
    set L1 : ℝ → ℂ := fun τ => G (projIcc 0 1 zero_le_one τ, z) with hL1
    set M : ℝ → ℂ := fun τ => L (F ((τ:ℂ) * Complex.I)) with hM
    have hn : ∀ τ : ℝ, ‖(τ:ℂ) * Complex.I‖ = |τ| := by
      intro τ; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have him : ∀ τ : ℝ, ((τ:ℂ) * Complex.I).im = τ := by intro τ; simp
    have hL1c : ContinuousOn L1 (Icc 0 t0) :=
      (G.continuous.comp (continuous_projIcc.prodMk continuous_const)).continuousOn
    have hFI : ContinuousOn (fun τ : ℝ => F ((τ:ℂ) * Complex.I)) (Icc 0 t0) := by
      intro τ hτ
      have hc : Continuous fun τ : ℝ => (τ:ℂ) * Complex.I := Complex.continuous_ofReal.mul continuous_const
      have hw : ContinuousWithinAt F {w : ℂ | 0 ≤ w.im} ((τ:ℂ) * Complex.I) := by
        rcases hτ.1.lt_or_eq with h | h
        · have ho : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
          exact (hFh.continuousAt (ho.mem_nhds (show 0 < ((τ:ℂ) * Complex.I).im by rwa [him]))).continuousWithinAt
        · rw [← h]; simpa using h0c
      exact hw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hc.continuousAt.continuousWithinAt,
        eventually_mem_nhdsWithin.mono fun x hx => show 0 ≤ ((x:ℂ) * Complex.I).im by rw [him]; exact hx.1⟩)
    have hMc : ContinuousOn M (Icc 0 t0) := by
      refine ContinuousOn.add continuousOn_const (ContinuousOn.clog (hFI.div_const _) fun τ hτ => hslit _ ?_)
      refine hnear _ (by rw [him]; exact hτ.1) ?_
      rw [hn, abs_of_nonneg hτ.1]; exact hτ.2.trans_lt t0r
    have he : ∀ τ ∈ Icc (0:ℝ) t0, Complex.exp (L1 τ) = Complex.exp (M τ) := by
      intro τ hτ
      have e1 : Complex.exp (L1 τ) = F ((τ:ℂ) * Complex.I) := by
        rw [hL1]; simp only
        rw [hGe, projIcc_of_mem zero_le_one (hI τ hτ)]
        simp [hz, hp0]
      have hne' : F ((τ:ℂ) * Complex.I) ≠ 0 := e1 ▸ Complex.exp_ne_zero _
      rw [e1, hM]; simp only
      rw [hLe _ hne']
    have h00 : L1 0 = M 0 := by
      have e1 : L1 0 = g 0 := by
        rw [hL1]; simp only
        rw [projIcc_left]; exact hG0 z
      rw [e1, hg0, hM, hL]; simp [div_self hF0]
    have h := IGBlueprint.Lib.N77_4Match.lift_const (L := L1) (M := M) ordConnected_Icc hL1c hMc he
      (v := 0) (w := t0) ⟨le_rfl, t0p.le⟩ ⟨t0p.le, le_rfl⟩
    rw [h00, sub_self, sub_eq_zero] at h
    refine ⟨M t0, ⟨(t0:ℂ) * Complex.I, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · show 0 < ((t0:ℂ) * Complex.I).im
      rw [him]; exact t0p
    · rw [mem_ball_zero_iff, hn, abs_of_pos t0p]; exact t0r
    · refine ⟨(⟨t0, t0p.le, t01⟩, z), ⟨t0p, mem_univ _⟩, ?_⟩
      rw [← h, hL1]; simp only
      rw [projIcc_of_mem zero_le_one (hI t0 ⟨t0p.le, le_rfl⟩)]
  refine ⟨K, hTc.union' hmeet hKc, hKW, fun v hv => ?_⟩
  rw [← hG0 ⟨v, hv⟩]
  refine map_mem_closure (s := I0 ×ˢ univ) G.continuous ?_ (fun x hx => mem_image_of_mem _ hx)
  rw [closure_prod_eq, closure_univ]
  refine ⟨?_, mem_univ _⟩
  rw [hI0, closure_Ioi' ⟨1, zero_lt_one⟩]
  exact self_mem_Ici

/-- An arc of one line which lies on another one contains an arc of that one. -/
theorem noRun_symm {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : NoRun g f) : NoRun f g := by
  intro x y hxy hsub
  obtain ⟨x', y', h', e⟩ := arc_transfer hf hg hxy fun u hu => hsub (mem_image_of_mem _ hu)
  refine h x' y' h' ?_
  rw [← e]
  exact image_subset_range _ _

/-- What two lines of an ordered chain share lies on every line between them. -/
theorem chain_between (C : ℤ → Passage) (hC : ∀ k, ProperLine (C k).pos) (hlow : ∀ k, Low (C k) (C (k+1)))
    {p q r : ℤ} (hpq : p < q) (hqr : q < r) : range (C p).pos ∩ range (C r).pos ⊆ range (C q).pos := by
  have mono : ∀ a b : ℤ, a ≤ b → (C a).below ⊆ (C b).below ∧ (C b).above ⊆ (C a).above := by
    intro a b hab
    induction b, hab using Int.le_induction with
    | base => exact ⟨Subset.rfl, Subset.rfl⟩
    | succ n _ ih => exact ⟨ih.1.trans (hlow n).1, (hlow n).2.1.trans ih.2⟩
  rintro z ⟨hp, hr⟩
  have h1 : z ∈ closure (C q).below := by
    have h := (hlow p).2.2.1 hp
    exact closure_mono (mono (p+1) q (by omega)).1 h
  have h2 : z ∈ closure (C q).above := by
    have h := (hlow (r-1)).2.2.2
    rw [sub_add_cancel] at h
    exact closure_mono (mono q (r-1) (by omega)).2 (h hr)
  obtain ⟨hUo, hDo, hUD, hcov, -⟩ := (hC q).sides
  by_contra hc
  have h3 : z ∈ upSet (C q).pos ∪ downSet (C q).pos := by rw [hcov]; exact hc
  rcases h3 with h3 | h3
  · exact (hUD.closure_right hUo).le_bot ⟨h3, h1⟩
  · exact (hUD.symm.closure_right hDo).le_bot ⟨h3, h2⟩

/-- In a chain `a_i ≤ b_i ≤ a_{i+1}` in which neighbours share no arc, no two lines share one. -/
theorem noRun_chain (A B : ℤ → Passage) (hA : ∀ i, ProperLine (A i).pos) (hB : ∀ i, ProperLine (B i).pos)
    (h1 : ∀ i, Low (A i) (B i)) (h2 : ∀ i, Low (B i) (A (i+1)))
    (n1 : ∀ i, NoRun (A i).pos (B i).pos) (n2 : ∀ i, NoRun (B i).pos (A (i+1)).pos) (n m : ℤ) :
    NoRun (A n).pos (B m).pos := by
  set C : ℤ → Passage := fun k => if k % 2 = 0 then A (k/2) else B (k/2) with hCd
  have ce : ∀ i, C (2*i) = A i := by
    intro i
    simp only [hCd]
    rw [if_pos (by omega), show 2*i/2 = i by omega]
  have co : ∀ i, C (2*i+1) = B i := by
    intro i
    simp only [hCd]
    rw [if_neg (by omega), show (2*i+1)/2 = i by omega]
  have hC : ∀ k, ProperLine (C k).pos := by
    intro k
    simp only [hCd]
    split
    · exact hA _
    · exact hB _
  have hlow : ∀ k, Low (C k) (C (k+1)) := by
    intro k
    rcases Int.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [show k = 2*i by omega, ce, co]; exact h1 i
    · rw [hi, co, show 2*i+1+1 = 2*(i+1) by ring, ce]; exact h2 i
  intro x y hxy hsub
  by_cases hnm : n ≤ m
  · refine n1 n x y hxy fun z hz => ?_
    rcases hnm.lt_or_eq with h | h
    · have := chain_between C hC hlow (p := 2*n) (q := 2*n+1) (r := 2*m+1) (by omega) (by omega)
      rw [ce, co, co] at this
      refine this ⟨?_, hsub hz⟩
      exact (image_subset_range _ _) hz
    · exact h ▸ hsub hz
  · refine noRun_symm (hA n) (hB (n-1)) (by simpa using n2 (n-1)) x y hxy fun z hz => ?_
    rcases (show m ≤ n-1 by omega).lt_or_eq with h | h
    · have := chain_between C hC hlow (p := 2*m+1) (q := 2*(n-1)+1) (r := 2*n) (by omega) (by omega)
      rw [co, co, ce] at this
      exact this ⟨hsub hz, (image_subset_range _ _) hz⟩
    · exact h ▸ hsub hz

/-- The translate of a line by `i` full turns (`Passage.translate`). -/
def mv (p : Passage) (i : ℤ) : Passage := {p with pos := deck i ∘ p.pos}

theorem line_translate {p : Passage} (hp : p.line) (i : ℤ) : (mv p i).line := by
  refine ⟨hp.1, ?_, ?_, ?_, ?_⟩
  · exact (show Continuous (deck i) by unfold deck; fun_prop).comp hp.2.1
  · exact (show Function.Injective (deck i) from fun x y h => by
      unfold deck at h; exact add_right_cancel h).comp hp.2.2.1
  · exact hp.2.2.2.1.congr fun u => by simp [mv, deck, fullTurn]
  · exact hp.2.2.2.2.congr fun u => by simp [mv, deck, fullTurn]

theorem deck_deck (i j : ℤ) (w : ℂ) : deck i (deck j w) = deck (j + i) w := by
  unfold deck
  push_cast
  ring

theorem exp_deck (i : ℤ) (w : ℂ) : Complex.exp (deck i w) = Complex.exp w := by
  unfold deck
  rw [Complex.exp_add, show (fullTurn : ℂ) * i * Complex.I = i * (2 * Real.pi * Complex.I) by
    unfold fullTurn; push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The exchange inside the closure of one lifted disk.** `a` agrees with the `k`-th translate
of `a2` outside a middle stretch. The middle stretch of `a` lies in the closure of a connected set
`Ω` of the preimage of `W`, which contains a point of that translate of `a2`, and `q` avoids the
preimage of `W`. If `a2` is ordered with `q` then `a` is ordered with `mv q k`. -/
theorem exchange {a a2 q : Passage} (ha : a.line) (ha2 : a2.line) (hq : q.line) {k : ℤ} {s t : ℝ}
    (hl : ∀ u ≤ s, a.pos u ∈ range (deck k ∘ a2.pos))
    (hr : ∀ u, t ≤ u → a.pos u ∈ range (deck k ∘ a2.pos))
    (hmid : ∀ u ∈ Icc s t, Complex.exp (a.pos u) ∈ Complex.exp '' range a2.pos ∨
      ∀ v, Complex.exp (q.pos v) ≠ Complex.exp (a.pos u))
    {W Ω : Set ℂ} (hqW : ∀ v, Complex.exp (q.pos v) ∉ W) (hΩ : IsPreconnected Ω)
    (hΩW : Ω ⊆ Complex.exp ⁻¹' W) {w : ℝ} (hw : deck k (a2.pos w) ∈ Ω)
    (hcl : ∀ u ∈ Icc s t, a.pos u ∈ closure Ω)
    (hord : ∀ i : ℤ, Low (mv a2 i) (mv q i) ∧ Low (mv q i) (mv a2 (i+1)) ∧
      ¬ (mv a2 i).sharedAny (mv q i) ∧ ¬ (mv q i).sharedAny (mv a2 (i+1)))
    (i : ℤ) : Low (mv a i) (mv (mv q k) i) ∧
      Low (mv (mv q k) i) (mv a (i+1)) ∧
      ¬ (mv a i).sharedAny (mv (mv q k) i) ∧
      ¬ (mv (mv q k) i).sharedAny (mv a (i+1)) ∧
      logPartition (mv a i) (mv (mv q k) i) (mv a (i+1)) := by
  have eb : mv (mv q k) i = mv q (k + i) := by
    unfold mv
    congr 1
    funext u
    exact deck_deck i k (q.pos u)
  rw [eb]
  have P : ∀ (p : Passage), p.line → ∀ j : ℤ, ProperLine (mv p j).pos := fun p hp j =>
    N29_5.properLine_of_line (line_translate hp j)
  have step : ∀ (p : Passage) (j : ℤ), (mv p (j + 1)).pos = deck 1 ∘ (mv p j).pos := by
    intro p j
    funext u
    exact (deck_deck 1 j (p.pos u)).symm
  have nr : ∀ n m : ℤ, NoRun (mv a2 n).pos (mv q m).pos :=
    noRun_chain (fun j => mv a2 j) (fun j => mv q j) (P a2 ha2) (P q hq)
      (fun j => (hord j).1) (fun j => (hord j).2.1)
      (fun j => noRun_of_no_sharedAny (P a2 ha2 j) (P q hq j) ha2.1 hq.1 (hord j).2.2.1)
      (fun j => noRun_of_no_sharedAny (P q hq j) (P a2 ha2 (j+1)) hq.1 ha2.1 (hord j).2.2.2)
  have inr : ∀ (j : ℤ) u, a.pos u ∈ range (deck k ∘ a2.pos) →
      (mv a j).pos u ∈ range (mv a2 (k + j)).pos := by
    rintro j u ⟨v, hv⟩
    exact ⟨v, (deck_deck j k (a2.pos v)).symm.trans (congrArg (deck j) hv)⟩
  have hper : ∀ (j : ℤ) (z : ℂ), deck j z ∈ Complex.exp ⁻¹' W ↔ z ∈ Complex.exp ⁻¹' W := by
    intro j z
    simp [exp_deck]
  have hdc : ∀ j : ℤ, Continuous (deck j) := fun j => by unfold deck; fun_prop
  -- the copy of `Ω` moved by `j`
  have hΩj : ∀ j : ℤ, IsPreconnected (deck j '' Ω) := fun j => hΩ.image _ (hdc j).continuousOn
  have hptW : ∀ j : ℤ, deck (k+j) (a2.pos w) ∈ deck j '' Ω := fun j =>
    ⟨_, hw, deck_deck j k _⟩
  have hoff : ∀ j m : ℤ, deck j '' Ω ⊆ (range (mv q m).pos)ᶜ := by
    rintro j m _ ⟨z, hz, rfl⟩ ⟨v, hv⟩
    refine hqW v ?_
    have h : Complex.exp (deck m (q.pos v)) = Complex.exp (deck j z) := congrArg Complex.exp hv
    rw [exp_deck, exp_deck] at h
    rw [h]; exact hΩW hz
  have hclj : ∀ (j : ℤ) u, u ∈ Icc s t → (mv a j).pos u ∈ closure (deck j '' Ω) := fun j u hu =>
    show deck j (a.pos u) ∈ closure (deck j '' Ω) from
      map_mem_closure (hdc j) (hcl u hu) fun z hz => mem_image_of_mem _ hz
  set b := mv q (k+i) with hb
  have B := P q hq (k+i)
  obtain ⟨hUo, hDo, hUD, hcov, -⟩ := B.sides
  have hptq : ∀ j, deck (k+j) (a2.pos w) ∉ range b.pos := fun j => hoff j (k+i) (hptW j)
  have hsplit : ∀ j : ℤ, deck j '' Ω ⊆ downSet b.pos ∨ deck j '' Ω ⊆ upSet b.pos := fun j =>
    (hΩj j).subset_or_subset hDo hUo hUD.symm (by rw [union_comm, hcov]; exact hoff j (k+i))
  have hdown : deck i '' Ω ⊆ downSet b.pos := by
    refine (hsplit i).resolve_right fun h => ?_
    have h1 : deck (k+i) (a2.pos w) ∈ closure (downSet b.pos) :=
      (hord (k+i)).1.2.2.1 ⟨w, rfl⟩
    exact (hUD.closure_right hUo).le_bot ⟨h (hptW i), h1⟩
  have hup : deck (i+1) '' Ω ⊆ upSet b.pos := by
    refine (hsplit (i+1)).resolve_left fun h => ?_
    have h1 : deck (k+(i+1)) (a2.pos w) ∈ closure (upSet b.pos) := by
      rw [← add_assoc]
      exact (hord (k+i)).2.1.2.2.2 ⟨w, rfl⟩
    exact (hUD.symm.closure_right hDo).le_bot ⟨h (hptW (i+1)), h1⟩
  have cdown : closure (downSet b.pos) ⊆ downSet b.pos ∪ range b.pos := by
    intro z hz
    by_contra hc
    have h3 : z ∈ upSet b.pos ∪ downSet b.pos := by rw [hcov]; exact fun h => hc (Or.inr h)
    rcases h3 with h3 | h3
    · exact (hUD.closure_right hUo).le_bot ⟨h3, hz⟩
    · exact hc (Or.inl h3)
  have cup : closure (upSet b.pos) ⊆ upSet b.pos ∪ range b.pos := by
    intro z hz
    by_contra hc
    have h3 : z ∈ upSet b.pos ∪ downSet b.pos := by rw [hcov]; exact fun h => hc (Or.inr h)
    rcases h3 with h3 | h3
    · exact hc (Or.inl h3)
    · exact (hUD.symm.closure_right hDo).le_bot ⟨h3, hz⟩
  have d : ∀ j : ℤ, ∀ x y, x < y → s ≤ x → y ≤ t → ¬ (mv a j).pos '' Icc x y ⊆ range b.pos := by
    intro j x y hxy hsx hyt hsub
    have A := P a ha j
    have hcover : ∀ u ∈ Icc x y, ∃ n : ℤ, (mv a j).pos u ∈ range (mv a2 n).pos := by
      intro u hu
      have hus : u ∈ Icc s t := ⟨hsx.trans hu.1, hu.2.trans hyt⟩
      rcases hmid u hus with ⟨_, ⟨v, rfl⟩, h⟩ | h
      · have h' : Complex.exp (a2.pos v) = Complex.exp ((mv a j).pos u) :=
          h.trans (exp_deck j (a.pos u)).symm
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'.symm
        refine ⟨n, v, ?_⟩
        show deck n (a2.pos v) = (mv a j).pos u
        rw [hn]; unfold deck fullTurn; push_cast; ring
      · obtain ⟨v, hv⟩ := hsub (mem_image_of_mem _ hu)
        refine (h (v := v) ?_).elim
        have h' : Complex.exp (deck (k+i) (q.pos v)) = Complex.exp (deck j (a.pos u)) :=
          congrArg Complex.exp hv
        rwa [exp_deck, exp_deck] at h'
    have : CompactSpace (Icc x y) := isCompact_iff_compactSpace.1 isCompact_Icc
    have : Nonempty (Icc x y) := ⟨⟨x, le_rfl, hxy.le⟩⟩
    have hcl' : ∀ n : ℤ, IsClosed {u : Icc x y | (mv a j).pos u ∈ range (mv a2 n).pos} := fun n =>
      ((isClosedEmbedding_of_proper (P a2 ha2 n)).isClosed_range).preimage
        (A.cont.comp continuous_subtype_val)
    obtain ⟨n, u0, hu0⟩ := nonempty_interior_of_iUnion_of_closed hcl'
      (eq_univ_of_forall fun u => mem_iUnion.2 (hcover u u.2))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u0 hu0
    set x' := max x (u0.1 - ε/2) with hx'
    set y' := min y (u0.1 + ε/2) with hy'
    have hxy' : x' < y' := by
      have h1 := u0.2.1
      have h2 := u0.2.2
      rw [hx', hy', max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨hxy, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hin : ∀ u ∈ Icc x' y', (mv a j).pos u ∈ range (mv a2 n).pos := by
      intro u hu
      have hu' : u ∈ Icc x y := ⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩
      have h1 := (le_max_right x (u0.1 - ε/2)).trans hu.1
      have h2 := hu.2.trans (min_le_right y (u0.1 + ε/2))
      refine interior_subset (s := {u : Icc x y | (mv a j).pos u ∈ range (mv a2 n).pos})
        (hball (show (⟨u, hu'⟩ : Icc x y) ∈ ball u0 ε from ?_))
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨x'', y'', hxy'', e⟩ := arc_transfer A (P a2 ha2 n) hxy' hin
    refine nr n (k+i) x'' y'' hxy'' ?_
    rw [← e]
    exact (image_mono (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))).trans hsub
  have O := hord (k + i)
  have e2 : (mv a2 (k + i + 1)).pos = deck 1 ∘ (mv a2 (k + i)).pos := step a2 (k + i)
  refine ordered_swap_touch (a2 := mv a2 (k + i)) (c2 := mv a2 (k + i + 1))
    (line_translate ha i) (line_translate ha2 _) (line_translate hq _) (line_translate ha _)
    (line_translate ha2 _) (step a i) e2
    (fun u hu => inr i u (hl u hu)) (fun u hu => inr i u (hr u hu))
    (fun u hu => ?_) (fun u hu => ?_) (d i) (d (i+1)) O.1 O.2.1 O.2.2.1 O.2.2.2
  · exact cdown (closure_mono hdown (hclj i u hu))
  · exact cup (closure_mono hup (hclj (i+1) u hu))

end IGBlueprint.Lib.N77_4Flank
