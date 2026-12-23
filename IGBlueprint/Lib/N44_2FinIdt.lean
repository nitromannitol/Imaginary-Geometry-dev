import IGBlueprint.Lib.N44_2FinOdr

/-!
# Node 44.2, step `EdgeStep`: the mean behind the two arms is the force mean of the target

`Vals`: what is used of the mean `M` of the field given the two arms. `Vals.limits`: the boundary values of its word in the frame of the target.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N43_5Fin (Arcs off off2 isClosed_trace' word Grows word_harm word_growth word_growth_inf isOpen_off2 off2_eq one_side bank_of_miss same_bank isOpen_off vanish chartBound_add chartBound_smul chartBound_bdd ivt)
open IGBlueprint.Lib.N33_1FinBd (turnAt)

variable {z : ℂ} {L R : Curve} {X : HalfPath} {t : ℝ≥0} {e p p' : ℝ} {K : ℝ} {w w' : Word} {M : HField}

/-- **What is known of the mean** `M` given the two arms. -/
structure Vals (K : ℝ) (w : Word) (X : HalfPath) (t : ℝ≥0) (e : ℝ) (L R : Curve) (M : HField) : Prop where
  harm : HarmonicDist M (off2 L R)
  grows : Grows (L.finiteTrace ∪ R.finiteTrace) M
  pieces : ∀ s, ∃ T : HField, poissonPieces K (off (Frame.armS s L R)) T ∧ inheritsOn (off (Frame.armS s L R)) (off2 L R) T M
  line : inheritsOn H (off2 L R) (regular hWin (w.mean K)) M
  arc : ∀ s α β, α < β → (∀ y ∈ Ioo α β, Fi X t (y : ℝ) ≠ -e ∧ pt (Fe X t e (y : ℝ)) ∈ half ∧ pt (Fe X t e (y : ℝ)) ∈ (Frame.armS s L R).trace) →
    ∃ u ∈ Ioo α β, Tendsto (word (Fe X t e) (Th X t e) (chi K) M) (𝓝[H] (u : ℂ)) (𝓝 (s.select (-lam K) (lam K)))

/-- The words of the two half-planes. -/
structure Moved (K : ℝ) (w w' : Word) (e : ℝ) : Prop where
  legal : w'.legal
  heights : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, w'.heights K y = w.heights K (e * y / (e + y)) + chi K * turnAt e y

theorem line_neBot (y : ℝ) : (𝓝[H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
  have h1 : (y : ℂ) ∈ QuantumZipper.Hbar := by show 0 ≤ (y : ℂ).im; simp
  rwa [← InteractingSLE.closure_H] at h1)

namespace Frame
variable (G : Frame X t e z L R p p')
include G

/-- Beyond an edge the boundary values are real. -/
theorem outer_real {d : Side} {y : ℝ} (hy : d.sign * X.edge d t < d.sign * y) (hn : Fi X t y ≠ -e) :
    ∃ x : ℝ, X.extent d t < d.sign * x ∧ Fi X t y = x ∧ y = Bv X t x ∧ x ≠ -e ∧ Fe X t e y = ((e * x / (e + x) : ℝ) : ℂ) := by
  obtain ⟨x, h1, h2, -⟩ := Fi_out G.va hy
  have h3 : x ≠ -e := fun h => hn (by rw [h2, h]; push_cast; rfl)
  exact ⟨x, h1, h2, (free_edge G.va h1 h2).1, h3, by rw [(Fe_val G.va (by simp) hn).2, h2, psi_real h3]⟩

/-- There the chart is a bank chart of the half-plane. -/
theorem outer_bank {d : Side} {y : ℝ} (hy : d.sign * X.edge d t < d.sign * y) (hn : Fi X t y ≠ -e) :
    ∃ r, bankChart H r fun v => Fe X t e (v + y) := by
  have hO : IsOpen {y : ℝ | d.sign * X.edge d t < d.sign * y} := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 ((show ∀ᶠ y' in 𝓝 y, y' ∈ {y : ℝ | d.sign * X.edge d t < d.sign * y} from hO.mem_nhds hy).and (G.contAt hn).2)
  have hsh := N43_5Fin.conf_shift G.conf y
  refine ⟨r, hr, hsh.1.mono inter_subset_left, hsh.2.injOn.mono inter_subset_left, fun v hv => (G.sub (hsh.2.mapsTo hv.1)).1, fun x hx S hS hSc => ?_⟩
  have h1 := hb (show x + y ∈ ball y r by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨x', -, -, -, -, h2⟩ := G.outer_real h1.1 h1.2
  have h3 := Fe_lim G.va h1.2
  rw [h2] at h3
  have h4 : Tendsto (fun v : ℂ => v + y) (𝓝[halfDisk r] (x : ℂ)) (𝓝[H] ((x + y : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · push_cast; exact ((continuous_id.add continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv using N43_5Fin.shift_mem hv.1 y
  exact (h3.comp h4).eventually (hSc.isClosed.isOpen_compl.mem_nhds fun h => H_ne (hS h) _ rfl)

/-- **The values beyond the edges.** -/
theorem outer_lim (hW : Moved K w w' e) (v : Vals K w X t e L R M) : ∃ E : Set ℝ, E.Finite ∧ ∀ (d : Side) (y : ℝ), y ∉ E → d.sign * X.edge d t < d.sign * y →
    ∃ x : ℝ, X.extent d t < d.sign * x ∧ y = Bv X t x ∧ Tendsto (word (Fe X t e) (Th X t e) (chi K) M) (𝓝[H] (y : ℂ)) (𝓝 (w'.heights K x)) := by
  obtain ⟨S, hS, hh⟩ := hW.heights
  have hmk : w.marks.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert _
  have hinj : {x : ℝ | x ≠ -e ∧ e * x / (e + x) ∈ w.marks}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x : ℝ => e * x / (e + x)) (hmk.subset ?_) fun a h1 b h2 h => ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · have h3 : psi e a = psi e b := by rw [psi_real h1.1, psi_real h2.1]; exact congrArg _ h
      exact_mod_cast psi_inj G.ne (real_ne h1.1) (real_ne h2.1) h3
  refine ⟨Bv X t '' (insert (-e) (S ∪ {x : ℝ | x ≠ -e ∧ e * x / (e + x) ∈ w.marks})), ((hS.union hinj).insert _).image _, fun d y hyE hy => ?_⟩
  obtain ⟨x, h1, h2, -⟩ := Fi_out G.va hy
  have h3 : y = Bv X t x := (free_edge G.va h1 h2).1
  have h4 : x ∉ insert (-e) (S ∪ {x : ℝ | x ≠ -e ∧ e * x / (e + x) ∈ w.marks}) := fun h => hyE ⟨x, h, h3.symm⟩
  simp only [mem_insert_iff, mem_union, mem_ofPred_eq, not_or, not_and] at h4
  obtain ⟨h5, h6, h7⟩ := h4
  have hn : Fi X t y ≠ -e := by rw [h2]; exact real_ne h5
  have hFe : Fe X t e y = ((e * x / (e + x) : ℝ) : ℂ) := by rw [(Fe_val G.va (by simp) hn).2, h2, psi_real h5]
  refine ⟨x, h1, h3, ?_⟩
  obtain ⟨r, hb⟩ := G.outer_bank hy hn
  have hms := N37_3.mean_spec K w
  have hMean : N43_5Fin.Mean (w.mean K) := N43_5Fin.mean_word K w
  have hT := N43_5Fin.harmonicDist_regular hMean
  have a1 := same_bank subset_rfl (isOpen_off2 L R) sdiff_subset hT v.harm v.line G.sub G.conf hb
  have hval : ∀ q ∈ H, hvalue (regular hWin (w.mean K)) q = w.mean K q := fun q hq => by
    obtain ⟨g, b1, b2⟩ := hT
    exact N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H subset_rfl hms.1 (fun φ hφ => N25_2.regular_apply (N37_3Cy.locInt_harmH hms.1) φ) hq
  have a2 : Tendsto (fun q => w.mean K (Fe X t e q)) (𝓝[H] (y : ℂ)) (𝓝 (w.heights K (e * x / (e + x)))) := by
    refine (hms.2.2 _ (h7 h5)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [← hFe]; exact Fe_lim G.va hn
    · filter_upwards [self_mem_nhdsWithin] with q hq using (G.sub (G.conf.2.mapsTo hq)).1
  have a3 : Tendsto (Th X t e) (𝓝[H] (y : ℂ)) (𝓝 (-turnAt e x)) := by
    have b1 : Tendsto (fun q => targetArgument e (Fi X t q)) (𝓝[H] (y : ℂ)) (𝓝 (-turnAt e x)) := by
      refine (targ_lim h5).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · rw [← h2]; exact Fi_lim G.va t y
      · filter_upwards [self_mem_nhdsWithin] with q hq using (Fi_H G.va hq).1
    have b2 := b1.add (al_free G.va hy).neg
    rwa [neg_zero, add_zero] at b2
  have a4 := (a1.add a2).sub (a3.const_mul (chi K))
  rw [hh x h6]
  have e1 : 0 + w.heights K (e * x / (e + x)) - chi K * -turnAt e x = w.heights K (e * x / (e + x)) + chi K * turnAt e x := by ring
  rw [e1] at a4
  refine a4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [hval _ (G.sub (G.conf.2.mapsTo hq)).1]
  unfold word; ring

/-- The limits exist and are locally constant off a finite set. -/
theorem inner_lim (v : Vals K w X t e L R M) : ∃ E : Set ℝ, E.Finite ∧ ∀ y ∉ E, ∃ c : ℝ, ∀ᶠ y' : ℝ in 𝓝 y,
    Tendsto (word (Fe X t e) (Th X t e) (chi K) M) (𝓝[H] (y' : ℂ)) (𝓝 c) := by
  have hL : off2 L R ⊆ off L := sdiff_subset_sdiff_right subset_union_left
  have hR : off2 L R ⊆ off R := sdiff_subset_sdiff_right subset_union_right
  obtain ⟨T₁, h1, h2⟩ := v.pieces .left
  obtain ⟨T₂, h3, h4⟩ := v.pieces .right
  obtain ⟨E₁, f1, k1⟩ := one_side (isOpen_off L) sdiff_subset (isOpen_off2 L R) hL h1 v.harm h2 G.comp G.conf (Th_lift G.va G.ne)
  obtain ⟨E₂, f2, k2⟩ := one_side (isOpen_off R) sdiff_subset (isOpen_off2 L R) hR h3 v.harm h4 G.comp G.conf (Th_lift G.va G.ne)
  have f3 : {x : ℝ | fr X t e (realPt x) = pt z}.Finite := Set.Subsingleton.finite fun a h b h' => G.seed_once h h'
  refine ⟨E₁ ∪ E₂ ∪ {x : ℝ | fr X t e (realPt x) = pt z}, (f1.union f2).union f3, fun y hy => ?_⟩
  simp only [mem_union, not_or, mem_ofPred_eq] at hy
  obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hy
  by_cases h : fr X t e (realPt y) ∈ R.trace
  · have hl : fr X t e (realPt y) ∉ L.trace := fun h' => hy3 (by
      have h5 : fr X t e (realPt y) ∈ L.trace ∩ R.trace := ⟨h', h⟩
      rwa [G.arcs.meet] at h5)
    exact k2 y hy2 (bank_of_miss G.comp G.ext hl)
  · refine k1 y hy1 (bank_of_miss (B := L) (A := R) ?_ G.ext h)
    rw [union_comm]; exact G.comp

end Frame

end IGBlueprint.Lib.N44_2Fin
