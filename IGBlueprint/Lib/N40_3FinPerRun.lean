import IGBlueprint.Lib.N40_3FinPerDat
import IGBlueprint.Lib.N40_3FinPerTip
import IGBlueprint.Lib.N40_3FinPerRd
import IGBlueprint.Lib.N28_2P10

/-!
# Node 40.3: the run is read from its field after all landings

`clean_after`: between a visit time and the first return there is no collision. `run_lnr`: almost surely, after every first
return after the last change, in all charts in small regions which do not see the marks away from the tip, the run is read
from its field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_1Fin (GoodPlane collision_of_repeat)
open IGBlueprint.Lib.N28_2P10 (Zero exists_simple contact_of_zero mem_outer_of_closure)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)
open IGBlueprint.Lib.N29_12Fin (Lab)
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (ratC over_mono)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {K : ℝ}

theorem clean_after {e : PlaneRay} (h : GoodPlane e) {q q' τ : ℝ} (hq : q ≤ q')
    (hX : ∀ x y, q' ≤ x → x < y → ∃ r ∈ Ioo x y, e.X r ∈ Ioo 0 (2 * π)) (hr : e.η τ ∈ e.trace q)
    (hno : ∀ v ∈ Ioo q τ, e.η v ∉ e.trace q) : ∀ v ∈ Ioo q' τ, ¬ Zero e v := by
  intro v hv h0
  obtain ⟨δ, hδ, hs⟩ := exists_simple h q τ
  obtain ⟨r, hr0, hXr⟩ := hX (max q' (v - δ)) v (le_max_left _ _) (max_lt hv.1 (by linarith))
  have hqr := hq.trans_lt ((le_max_left _ _).trans_lt hr0.1)
  have hδr := (le_max_right _ _).trans_lt hr0.1
  obtain ⟨t, ht, h1⟩ := contact_of_zero h hr0.2 hXr h0 (hs r v hqr.le hv.2.le (by linarith))
  obtain ⟨w, hw, he⟩ : ∃ w ≤ r, e.η w = e.η t := by
    rcases h1 with h1 | ⟨w, hw, h1⟩
    · exact absurd h1 (h.ne t)
    · exact ⟨w, hw, h1⟩
  have htτ : t < τ := ht.2.trans_lt hv.2
  have hqt : q < t := hqr.trans ht.1
  have hwq : q < w := by
    by_contra! h2
    exact hno t ⟨hqt, htτ⟩ (Or.inr ⟨w, h2, he⟩)
  have hwt : w < t := hw.trans_lt ht.1
  obtain ⟨h2, h3⟩ := N28_2P4.loop_of_plane h hwt he
  obtain ⟨w₀, hw₀, he₀⟩ : ∃ w₀ ≤ q, e.η w₀ = e.η τ := by
    rcases hr with h1 | ⟨w, hw, h1⟩
    · exact absurd h1 (h.ne τ)
    · exact ⟨w, hw, h1⟩
  have hC : IsClosed (e.η '' Icc w t) := (isCompact_Icc.image (N28_1Fin.continuous_eta h)).isClosed
  have h4 : e.η τ ∉ e.η '' Icc w t := by
    rintro ⟨x, hx, hxe⟩
    exact hno x ⟨hwq.trans_le hx.1, hx.2.trans_lt htτ⟩ (Or.inr ⟨w₀, hw₀, he₀.trans hxe.symm⟩)
  refine disjoint_left.1 h2 ?_ (mem_outer_of_closure hC (h3 τ htτ.le) h4)
  exact mem_insert_of_mem _ ⟨w₀, hw₀.trans hqt.le, he₀⟩

/-- The weight at a gap is one of finitely many sums. -/
theorem atGap_mem {S : List (ℝ × ℤ)} {a : CircleWord} (h : shape a = S) (c : ℝ) :
    ∃ s : Finset (Fin S.length), a.atGap c = ∑ i ∈ s, (S.get i).1 := by
  classical
  subst h
  have hl : a.data.length = (shape a).length := by simp [shape]
  refine ⟨Finset.univ.filter fun i => a.gap ⟨i.1, by rw [hl]; exact i.2⟩ = c, ?_⟩
  rw [Finset.sum_filter]
  refine Fintype.sum_equiv (finCongr hl) _ _ fun i => ?_
  have h1 : ((shape a).get (finCongr hl i)).1 = a.ρ i := congrArg Prod.fst (List.getElem_map ..)
  rw [h1]
  rfl

/-- The marks at the tip at a collision. -/
theorem tipW_of {a : CircleWord} (ho : a.ordered) {X : ℝ} {k : a.Idx} (hk : a.gap k = 2 * π - X)
    (hX : X = 0 ∨ X = 2 * π) (hb : ∀ i i', ¬ (a.gap i = 0 ∧ a.gap i' = 2 * π)) :
    ∃ E : Side, X = E.select 0 fullTurn ∧ TipW a E (a.atGap (E.select (2 * π) 0)) := by
  rcases hX with h | h
  · refine ⟨.left, h, fun i => ?_, rfl⟩
    have h1 := ho.2 i
    rw [h, sub_zero] at hk
    rcases h1.1.eq_or_lt with h2 | h2
    · exact absurd ⟨h2.symm, hk⟩ (hb i k)
    · rcases h1.2.eq_or_lt with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨h2, h3⟩
  · refine ⟨.right, h, fun i => ?_, rfl⟩
    have h1 := ho.2 i
    rw [h, sub_self] at hk
    rcases h1.2.eq_or_lt with h2 | h2
    · exact absurd ⟨hk, h2⟩ (hb k i)
    · rcases h1.1.eq_or_lt with h3 | h3
      · exact Or.inl h3.symm
      · exact Or.inr ⟨h3, h2⟩

/-- The state of the run at the time `τ` after its last change, in terms of the run. -/
theorem Inv.word {S : List (ℝ × ℤ)} {j : ℕ} {θ : ℝ} {g : PlaneField} {c : HeldRay} {x : St × DiskField}
    (h : Inv F p g S j θ c x) (v : ℝ≥0) : (ctS S j v x.1 (rd F x)).2.2.2.2 = c.marks (x.1.2.2.1 + v) := by
  rw [h.marks, atCut_eq_wd h.held.shp]; rfl

theorem Inv.gapX {S : List (ℝ × ℤ)} {j : ℕ} {θ : ℝ} {g : PlaneField} {c : HeldRay} {x : St × DiskField}
    (h : Inv F p g S j θ c x) (v : ℝ≥0) : c.e.X (x.1.2.2.1 + v) = (rd F x).W v - (rd F x).V j v := by
  conv_lhs => rw [← h.ext]
  unfold glued; exact cont_X_add v

/-- The gap of the source. -/
theorem src_gap {S : List (ℝ × ℤ)} {j : ℕ} {u : ℝ} {Θ : Set ℝ} (hs : Shp p.ρ j Θ S u) (w : ℝ) (v : ℕ → ℝ) :
    ∃ k : (wd S w v).Idx, (wd S w v).gap k = v j + 2 * π - w := by
  obtain ⟨hj, h1⟩ := List.getElem?_eq_some_iff.1 hs.src
  obtain ⟨i', h2, h3, -⟩ := gap_gpS (shape_wd (S := S) w v) ⟨j, by simp [wd, hj]⟩
  refine ⟨⟨j, by simp [wd, hj]⟩, h3.trans ?_⟩
  rw [gpS_wd]
  have h4 : i' = ⟨j, hj⟩ := Fin.ext h2
  rw [h4]
  have h5 : S.get ⟨j, hj⟩ = (p.ρ, 1) := h1
  rw [h5]; simp

instance : Countable Side := by
  have : Finite Side := Finite.of_surjective (fun b : Bool => if b then Side.left else .right) (by
    intro s; cases s
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩)
  infer_instance

/-- The conclusion for one run at one time. -/
def Lnrs (𝒩 : Set Nest) (p : Seed) (V : Window) (τ : ℝ) (a : CircleWord) (b : PlaneRay) (h : PlaneField) : Prop :=
  ∀ L : Lab, L.ok ⊤ → ∀ D ∈ regions, D ⊆ points V → D ⊆ points L.win → ∀ N ∈ 𝒩, ∀ i : ℚ × ℚ,
    (∀ k, a.gap k ∈ Ioo 0 (2 * π) → N24_3Fin.F (b.trace τ) (cis (a.v k)) ∉ D) →
      Lnr p L.sh D (ratC i) N τ (b.exitTime V) b h

theorem dat_lnrs (hp : p.sector K) (hk : flowing p.q) {S : List (ℝ × ℤ)} {j : ℕ} {θ : ℝ} (hs : N40_2Rep.Stage p S j θ)
    (hq : turnSum S = p.ρ) {𝒩 : Set Nest} (h𝒩 : 𝒩.Countable) (hN : ∀ N ∈ 𝒩, N.valid) {V : Window}
    {Ω : Type} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J] {Φ : Ω → St × DiskPair} {b : Ω → PlaneRay}
    {h : Ω → PlaneField} (hX : Dat p S j V J Φ b h) :
    ∀ᵐ x ∂J, (∃ E : Side, (b x).X (Φ x).1.2.2.1 = E.select 0 fullTurn ∧
        TipW (Φ x).1.2.2.2.2 E ((Φ x).1.2.2.2.2.atGap (E.select (2 * π) 0))) → Fst (b x) (Φ x).1.2.2.1 →
      Lnrs 𝒩 p V (Φ x).1.2.2.1 (Φ x).1.2.2.2.2 (b x) (h x) := by
  have key : ∀ᵐ x ∂J, ∀ (s : Finset (Fin S.length)) (E : Side) (L : Lab), ∀ D ∈ regions, ∀ N ∈ 𝒩, ∀ i : ℚ × ℚ,
      L.ok ⊤ → D ⊆ points V → D ⊆ points L.win → Seen p (Φ x).1.2.2.2.2 (b x) (Φ x).1.2.2.1 E (∑ i ∈ s, (S.get i).1) D →
        Fst (b x) (Φ x).1.2.2.1 → Lnr p L.sh D (ratC i) N (Φ x).1.2.2.1 ((b x).exitTime V) (b x) (h x) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun E => ae_all_iff.2 fun L =>
      (ae_ball_iff N27_5Fin.countable_regions).2 fun D hD => (ae_ball_iff h𝒩).2 fun N hNm => ae_all_iff.2 fun i => ?_
    by_cases hc : L.ok ⊤ ∧ D ⊆ points V ∧ D ⊆ points L.win ∧ -2 < ∑ i ∈ s, (S.get i).1
    · have hDo : IsOpen D := N27_5Fin.regions_open hD
      have hl : L.sh.over (win D) :=
        over_mono (show points (win D) ⊆ points L.win from (hDo.interior_eq).subset.trans hc.2.2.1) hc.1.over
      filter_upwards [run_read (E := E) hp hk hs hX hc.2.2.2 rfl hDo hc.2.1 hl (ratC i) (hN N hNm)] with x hx _ _ _ using hx
    · filter_upwards with x h0 h1 h2 h3
      exact absurd ⟨h0, h1, h2, h3.tip.gt h3.sums.legal⟩ hc
  filter_upwards [key, hX.ae] with x h1 h2 ⟨E, h3, h4⟩ hf L hL D hD hDV hDL N hNm i hoff
  obtain ⟨s, hsum⟩ := atGap_mem h2.held.shp (E.select (2 * π) 0)
  exact h1 s E L D hD N hNm i hL hDV hDL ⟨sums_of hs hp hq h2.held.shp h2.held.ord, h2.held.gen _, h2.held.w, hsum ▸ h4, h3, hoff⟩ hf

/-- **The run is read from its field after all its first returns.** -/
theorem run_lnr (hp : p.sector K) (hk : flowing p.q) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) {𝒩 : Set Nest}
    (h𝒩 : 𝒩.Countable) (hN : ∀ N ∈ 𝒩, N.valid) {V : ℕ → Window} (hV0 : ∀ n, (0 : ℂ) ∈ points (V n))
    (hVc : ∀ n, IsCompact (closure (points (V n)))) :
    ∀ᵐ x ∂wpField p.r, (runF F u p x.rep).stages ≠ [] → ∀ τ, (∀ i ∈ (runF F u p x.rep).stages, i.2 < τ) →
      Fst (runF F u p x.rep).e τ → ∀ n, τ < (runF F u p x.rep).e.exitTime (V n) →
        Lnrs 𝒩 p (V n) τ ((runF F u p x.rep).marks τ) (runF F u p x.rep).e
          (shift x.rep ((runF F u p x.rep).angle * p.σ)) := by
  obtain ⟨κ, hκ, W, hW, hE⟩ := run_ends hp hF hu
  have k1 : ∀ᵐ x ∂wpField p.r, ∀ (k : κ) (m n : ℕ) (q : ℚ), x ∈ (W k).E →
      let Φ := after F (cutV p (W k).S (W k).j (zst (W k).j m q)) ((W k).X x)
      Φ.1.2.2.1 < (runF F u p x.rep).e.exitTime (V n) →
        ((∃ E : Side, (runF F u p x.rep).e.X Φ.1.2.2.1 = E.select 0 fullTurn ∧
          TipW Φ.1.2.2.2.2 E (Φ.1.2.2.2.2.atGap (E.select (2 * π) 0))) → Fst (runF F u p x.rep).e Φ.1.2.2.1 →
        Lnrs 𝒩 p (V n) Φ.1.2.2.1 Φ.1.2.2.2.2 (runF F u p x.rep).e (shift x.rep ((W k).θ * p.σ))) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun m => ae_all_iff.2 fun n => ae_all_iff.2 fun q => ?_
    exact run_dat hp hF hu (W k) (hW k) (hE.mono fun x hx hk => (hx.2 k hk).1) (zst_stp hp (W k).stage m q) (hV0 n) (hVc n)
      fun J _ hD => dat_lnrs hp hk (W k).stage (W k).sum h𝒩 hN hD
  have k2 : ∀ᵐ x ∂wpField p.r, ∀ (k : κ) (m : ℕ) (q : ℚ), ((W k).X x).1 = ((W k).X x).1 ∧
      (((W k).X x).1, ((rd F ((W k).X x), ((W k).X x).2) : DiskPair)) ∉ bothZ p (W k).S (W k).j (zst (W k).j m q) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun m => ae_all_iff.2 fun q =>
      (hW k _ (read_null hF hp (W k).stage (nul_both hp (W k).stage (zst_stp hp (W k).stage m q)))).mono
        fun x hx => ⟨rfl, hx⟩
  filter_upwards [k1, k2, hE, run_off hp hF hu, ae_fl hp hF hu] with x a1 a2 a3 a4 a5 hne τ hτ hf n hlt
  obtain ⟨⟨k, hkE⟩, a3⟩ := a3
  obtain ⟨hI, hL⟩ := a3 k hkE
  set c := runF F u p x.rep with hc
  have hgp := goodPlane_of_nice a5.gen a5.ne a5.nice
  set y := ((W k).X x).1 with hy
  set d := rd F ((W k).X x) with hd
  have hdc : d ∈ N21_3.Cset := hI.ok.frm.reg.cont
  obtain ⟨i₀, hi₀, hi₀'⟩ := hL (hI.stages ▸ hne)
  have hyτ : y.2.2.1 < τ := by rw [← hi₀']; exact hτ i₀ (hI.stages ▸ hi₀)
  -- the last change
  obtain ⟨a, ha1, ha2⟩ : ∃ a, a < τ ∧ ∀ i ∈ c.stages, i.2 ≤ a := by
    have : ∀ l : Instructions, (∀ i ∈ l, i.2 < τ) → ∃ a, a < τ ∧ ∀ i ∈ l, i.2 ≤ a := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨τ - 1, by linarith, by simp⟩
      | cons i l ih =>
        intro h
        obtain ⟨a, h1, h2⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
        refine ⟨max a i.2, max_lt h1 (h i List.mem_cons_self), fun i' hi' => ?_⟩
        rcases List.mem_cons.1 hi' with rfl | hi'
        · exact le_max_right _ _
        · exact (h2 i' hi').trans (le_max_left _ _)
    exact this _ hτ
  obtain ⟨q₀, hq₀, hmem, hno⟩ := hf
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (max a q₀) y.2.2.1 < τ from max_lt (max_lt ha1 hq₀) hyτ)
  have hqa : a < q := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hq1
  have hqq : q₀ < q := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hq1
  have hqy : y.2.2.1 < q := (le_max_right _ _).trans_lt hq1
  have hclean : ∀ v ∈ Ico (q : ℝ) τ, ¬ Zero c.e v := by
    intro v hv
    refine clean_after hgp (q := q₀) (q' := max a q₀) (le_max_right _ _) (fun x' y' h1 h2 => ?_) hmem hno v
      ⟨((le_max_left _ _).trans_lt hq1).trans_le hv.1, hv.2⟩
    obtain ⟨r, h3, h4, -, h5⟩ := a4 hne x' (fun i hi => (ha2 i hi).trans ((le_max_left _ _).trans h1)) (y' - x') (by linarith)
    exact ⟨r, ⟨h3, by linarith⟩, h5⟩
  -- the time in the clock of the state
  set v : ℝ≥0 := (τ - y.2.2.1).toNNReal with hv
  have hvτ : y.2.2.1 + (v : ℝ) = τ := by rw [hv, Real.coe_toNNReal _ (by linarith)]; ring
  have hXd : ∀ u : ℝ≥0, gz (W k).j d u = c.e.X (y.2.2.1 + u) * (2 * π - c.e.X (y.2.2.1 + u)) := fun u => by
    rw [N40_3Fin.Inv.gapX hI u]; rfl
  have hZτ : Zero c.e τ := by
    rcases hmem with h1 | ⟨w, hw, h1⟩
    · exact absurd h1 (hgp.ne τ)
    · exact collision_of_repeat hgp (lt_of_le_of_lt hw hq₀) h1
  set m : ℕ := ⌈τ - q⌉₊ with hm
  have hsq : ((st q y : ℝ≥0) : ℝ) = q - y.2.2.1 := Real.coe_toNNReal _ (by linarith)
  have hz : zst (W k).j m q y d = v := by
    refine zst_eq hdc ?_ ?_ ?_ fun u hu1 hu2 h0 => ?_
    · rw [← NNReal.coe_le_coe, hsq]; linarith
    · rw [← NNReal.coe_le_coe, NNReal.coe_add, hsq]
      have := Nat.le_ceil (τ - (q : ℝ))
      rw [NNReal.coe_natCast]; linarith
    · rw [hXd, hvτ]
      rcases hZτ with h1 | h1 <;> rw [h1] <;> ring
    · rw [hXd] at h0
      rw [← NNReal.coe_le_coe, hsq] at hu1
      rw [← NNReal.coe_lt_coe] at hu2
      refine hclean (y.2.2.1 + u) ⟨by linarith, by linarith⟩ ?_
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by linarith)
  have hΦ : after F (cutV p (W k).S (W k).j (zst (W k).j m q)) ((W k).X x) =
      (ctS (W k).S (W k).j v y d, ctD p v (d, ((W k).X x).2)) := by
    rw [after_cutV hdc, hz]
  have hb := (a2 k m q).2
  have h1 := a1 k m n q hkE
  simp only [hΦ] at h1
  have hT : (ctS (W k).S (W k).j v y d).2.2.1 = τ := hvτ
  have hwd : (ctS (W k).S (W k).j v y d).2.2.2.2 = c.marks τ := by
    rw [← hvτ]; exact N40_3Fin.Inv.word hI v
  rw [hT, hwd, ← hI.angle] at h1
  refine h1 hlt ?_ ⟨q₀, hq₀, hmem, hno⟩
  -- the marks at the tip
  have hheld := N40_3Fin.Inv.later hI (W k).stage v
  have hsh : shape (c.marks τ) = (W k).S := by rw [← hwd]; exact hheld.shp
  have ho : (c.marks τ).ordered := by rw [← hwd]; exact hheld.ord
  obtain ⟨k₀, hk₀⟩ := src_gap (p := p) (W k).stage.shp (d.W v) fun i => d.V i v
  have hk₁ : ∃ k₀ : (c.marks τ).Idx, (c.marks τ).gap k₀ = 2 * π - c.e.X τ := by
    rw [← hwd]
    refine ⟨k₀, hk₀.trans ?_⟩
    rw [← hvτ, N40_3Fin.Inv.gapX hI v]; ring
  obtain ⟨k₁, hk₁⟩ := hk₁
  refine tipW_of ho hk₁ hZτ fun i i' ⟨h2, h3⟩ => hb ⟨?_, ?_⟩
  · show 0 < zst (W k).j m q y (radC d)
    rw [radC_of_mem hdc, hz, ← NNReal.coe_pos]; linarith
  · obtain ⟨i₁, -, h4, -⟩ := gap_gpS hsh i
    obtain ⟨i₂, -, h5, -⟩ := gap_gpS hsh i'
    refine mem_iUnion.2 ⟨i₁, mem_iUnion.2 ⟨i₂, ?_⟩⟩
    have h6 : (cutV p (W k).S (W k).j (zst (W k).j m q) (y, ((d, ((W k).X x).2) : DiskPair))).1.2.2.2.2 = c.marks τ := by
      have := congrArg (fun z : St × DiskPair => z.1.2.2.2.2) hΦ
      exact this.trans hwd
    show gpS _ (cutV p (W k).S (W k).j (zst (W k).j m q) (y, ((d, ((W k).X x).2) : DiskPair))).1.2.2.2.2 i₁ = 0 ∧
      gpS _ (cutV p (W k).S (W k).j (zst (W k).j m q) (y, ((d, ((W k).X x).2) : DiskPair))).1.2.2.2.2 i₂ = 2 * π
    rw [h6]
    exact ⟨h4 ▸ h2, h5 ▸ h3⟩

end IGBlueprint.Lib.N40_3Fin
