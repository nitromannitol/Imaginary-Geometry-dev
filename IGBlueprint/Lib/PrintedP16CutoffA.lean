import IGBlueprint.Lib.PrintedP16CutoffArc

/-!
# Components cut off by the path: the two sides

`theoremA_of` is `TheoremA` from the pieces `K6` and `Labels`. At a time before the cut the angle
from the tip increases along an arc of good points, so the points of the right side come before the
points of the left side. The point `m` is the supremum of the points of the right side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib

theorem fullTurn_pos : 0 < fullTurn := by unfold fullTurn; positivity

theorem cis_add_turn (a : ℝ) : cis (a + fullTurn) = cis a := N74_1Full.cis_add_two_pi a

theorem cis_add_int (a : ℝ) (k : ℤ) : cis (a + k * fullTurn) = cis a := by
  have h : ((a + k * fullTurn : ℝ) : ℂ) * Complex.I
      = (a : ℂ) * Complex.I + k * (2 * π * Complex.I) := by
    unfold fullTurn; push_cast; ring
  rw [cis, h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, cis]

theorem cis_ne {a b : ℝ} (h1 : a < b) (h2 : b < a + fullTurn) : cis b ≠ cis a :=
  N74_1Full.eq_of_cis_eq ⟨h1, h2⟩

theorem bdry_unique {f : ℂ → ℂ} {u : ℝ} {a b : ℂ} (ha : BdryValue f u a) (hb : BdryValue f u b) :
    a = b := by
  have := neBot_circle (cis_on_circle u)
  exact tendsto_nhds_unique ha hb

/-- No point is seen on both sides. -/
theorem not_both {e : PlaneRay} {F : ℂ → ℂ} {t u : ℝ} (hl : SeenIn e F t u (leftArc e t))
    (hr : SeenIn e F t u (rightArc e t)) : False := by
  obtain ⟨x, hx, hxv⟩ := hl
  obtain ⟨y, hy, hyv⟩ := hr
  exact cis_ne (hx.2.trans hy.1) (by linarith [hx.1, hy.2]) (bdry_unique hyv hxv)

theorem good_nhds {e : PlaneRay} {F : ℂ → ℂ} {S t u : ℝ} (h : AtCut e F S) (ht : t < S)
    (hu : cis u ∈ good e F S t) : ∀ᶠ v in 𝓝 u, cis v ∈ good e F S t := by
  obtain ⟨-, N, G, hN, huN, hG, hE, hG1, hoff⟩ := hu
  have hO : IsOpen (N ∩ G ⁻¹' (rest e t S)ᶜ) :=
    hG.continuousOn.isOpen_inter_preimage hN (k2 e F S t h ht).1.isClosed.isOpen_compl
  filter_upwards [(hO.preimage cont_cis).mem_nhds ⟨huN, hoff⟩] with v hv
  exact ⟨cis_on_circle v, N, G, hN, hv.1, hG, hE, hG1, hv.2⟩

/-- On a compact arc one time is enough. -/
theorem common_time {e : PlaneRay} {F : ℂ → ℂ} {S α β : ℝ} (h : AtCut e F S)
    (hp : ∀ u ∈ Icc α β, ∃ t < S, cis u ∈ good e F S t) :
    ∃ t < S, ∀ u ∈ Icc α β, cis u ∈ good e F S t := by
  refine isCompact_Icc.induction_on (p := fun s => ∃ t < S, ∀ u ∈ s, cis u ∈ good e F S t)
    ⟨S - 1, by linarith, fun u hu => hu.elim⟩ ?_ ?_ ?_
  · rintro s s' hs ⟨t, ht, hg⟩
    exact ⟨t, ht, fun u hu => hg u (hs hu)⟩
  · rintro s s' ⟨t, ht, hg⟩ ⟨t', ht', hg'⟩
    have hm := max_lt ht ht'
    refine ⟨max t t', hm, fun u hu => ?_⟩
    rcases hu with hu | hu
    · exact k3 e F S t _ h (le_max_left _ _) hm (hg u hu)
    · exact k3 e F S t' _ h (le_max_right _ _) hm (hg' u hu)
  · intro u hu
    obtain ⟨t, ht, hg⟩ := hp u hu
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (good_nhds h ht hg), t, ht, fun v hv => hv⟩

/-- The angle from the tip along an arc of good points. -/
theorem arc_theta {e : PlaneRay} {F : ℂ → ℂ} {S t α β : ℝ} (h : AtCut e F S) (ht : t < S)
    (hαβ : α ≤ β) (hlen : β < α + fullTurn) (hg : ∀ u ∈ Icc α β, cis u ∈ good e F S t) :
    (∃ (N : Set ℂ) (G : ℂ → ℂ), IsOpen N ∧ cis '' Icc α β ⊆ N ∧ DifferentiableOn ℂ G N ∧
      InjOn G N ∧ EqOn G (psi e F t) (N ∩ D)) ∧
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc α β) ∧ StrictMonoOn θ (Icc α β) ∧ ∀ u ∈ Icc α β,
      θ u ∈ Ioo 0 fullTurn ∧ BdryValue (psi e F t) u (cis (θ u - e.U t)) ∧
        cis (θ u - e.U t) ∉ rest e t S := by
  obtain ⟨h1, x, hxc, hxm, -, hx⟩ := arcLift e F S t α β h ht hαβ hlen hg
  refine ⟨h1, ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico fullTurn_pos (x α + e.U t) 0
  rw [zero_add, zsmul_eq_mul] at hk
  have hα := left_mem_Icc.2 hαβ
  set θ : ℝ → ℝ := fun u => x u + e.U t - k * fullTurn with hθ
  have hcis : ∀ u, cis (θ u - e.U t) = cis (x u) := fun u => by
    rw [← cis_add_int (θ u - e.U t) k]; congr 1; rw [hθ]; ring
  have hθc : ContinuousOn θ (Icc α β) := (hxc.add continuousOn_const).sub continuousOn_const
  have hθm : StrictMonoOn θ (Icc α β) := fun a ha b hb hab => by
    have := hxm ha hb hab
    simp only [hθ]; linarith
  have hne : ∀ u ∈ Icc α β, cis (θ u - e.U t) ≠ cis (-e.U t) := fun u hu => by
    rw [hcis]; exact (hx u hu).2
  have h0 : 0 < θ α := lt_of_le_of_ne hk.1 fun h0 => hne α hα (by rw [← h0, zero_sub])
  have h2 : ∀ u ∈ Icc α β, θ u < fullTurn := fun u hu => by
    by_contra hge
    obtain ⟨v, hv, hvt⟩ := intermediate_value_Icc hu.1 (hθc.mono (Icc_subset_Icc_right hu.2))
      (show fullTurn ∈ Icc (θ α) (θ u) from ⟨hk.2.le, not_lt.1 hge⟩)
    refine hne v ⟨hv.1, hv.2.trans hu.2⟩ ?_
    rw [hvt, ← cis_add_turn (-e.U t)]; congr 1; ring
  refine ⟨θ, hθc, hθm, fun u hu => ⟨⟨h0.trans_le (hθm.monotoneOn hα hu hu.1), h2 u hu⟩, ?_, ?_⟩⟩
  · rw [hcis]; exact (hx u hu).1
  · obtain ⟨-, N, G, hN, huN, hG, hE, -, hoff⟩ := hg u hu
    rw [hcis, bdry_unique (hx u hu).1 (tendsto_ext hN hG hE huN)]
    exact hoff

section Labels

variable {e : PlaneRay} {F : ℂ → ℂ} {t u θ : ℝ}

theorem seen_right (h0 : 0 < θ) (hv : BdryValue (psi e F t) u (cis (θ - e.U t)))
    (h : θ < e.cut t) : SeenIn e F t u (rightArc e t) := by
  unfold PlaneRay.cut at h
  exact ⟨_, ⟨by linarith, by linarith⟩, hv⟩

theorem left_mem (h1 : θ < fullTurn) (h : e.cut t < θ) :
    θ - fullTurn - e.U t ∈ leftArc e t := by
  unfold PlaneRay.cut at h
  exact ⟨by linarith, by linarith⟩

theorem cis_left (θ a : ℝ) : cis (θ - fullTurn - a) = cis (θ - a) := by
  rw [← cis_add_turn (θ - fullTurn - a)]; congr 1; ring

theorem seen_left (h1 : θ < fullTurn) (hv : BdryValue (psi e F t) u (cis (θ - e.U t)))
    (h : e.cut t < θ) : SeenIn e F t u (leftArc e t) :=
  ⟨_, left_mem h1 h, by rw [cis_left]; exact hv⟩

theorem lt_cut (hθ : θ ∈ Ioo 0 fullTurn) (hv : BdryValue (psi e F t) u (cis (θ - e.U t)))
    (h : SeenIn e F t u (rightArc e t)) : θ < e.cut t := by
  rcases lt_trichotomy θ (e.cut t) with h1 | h1 | h1
  · exact h1
  · obtain ⟨x, hx, hxv⟩ := h
    have h2 : e.cut t = fullTurn - e.X t := rfl
    have h3 := hθ.2
    exact absurd (bdry_unique hv hxv) (cis_ne (by linarith [hx.2]) (by linarith [hx.1]))
  · exact (not_both (seen_left hθ.2 hv h1) h).elim

theorem cut_lt (hθ : θ ∈ Ioo 0 fullTurn) (hv : BdryValue (psi e F t) u (cis (θ - e.U t)))
    (h : SeenIn e F t u (leftArc e t)) : e.cut t < θ := by
  rcases lt_trichotomy θ (e.cut t) with h1 | h1 | h1
  · exact (not_both h (seen_right hθ.1 hv h1)).elim
  · obtain ⟨x, hx, hxv⟩ := h
    have h2 : e.cut t = fullTurn - e.X t := rfl
    have h3 := hθ.1
    exact absurd (bdry_unique hv hxv) (cis_ne (by linarith [hx.2]) (by linarith [hx.1]))
  · exact h1

end Labels

theorem OnArc.mono {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} {J J' I : Set ℝ} (h : OnArc e F S t J I)
    (hJ : J' ⊆ J) : OnArc e F S t J' I := by
  obtain ⟨⟨N, G, hN, hJN, hG⟩, x, hx, hm, hu⟩ := h
  exact ⟨⟨N, G, hN, (image_mono hJ).trans hJN, hG⟩, x, hx.mono hJ, hm.mono hJ,
    fun u hu' => hu u (hJ hu')⟩

theorem OnArc.seen {e : PlaneRay} {F : ℂ → ℂ} {S t u : ℝ} {J I : Set ℝ} (h : OnArc e F S t J I)
    (hu : u ∈ J) : SeenIn e F t u I := by
  obtain ⟨-, x, -, -, hx⟩ := h
  exact ⟨x u, (hx u hu).1, (hx u hu).2.1⟩

section Arcs

variable {e : PlaneRay} {F : ℂ → ℂ} {S α β t₁ t₂ : ℝ} (h : AtCut e F S) (hc : e.coherentTo S)
  (hL : Labels) (hαβ : α ≤ β) (hlen : β < α + fullTurn) (ht₁ : t₁ < S) (ht₂ : t₂ < S)
  (hg : ∀ u ∈ Icc α β, cis u ∈ good e F S t₁)
include h hc hL hαβ hlen ht₁ ht₂ hg

/-- If the last point of an arc is seen on the right, so is the arc, at all later times. -/
theorem right_arc (hβ : cis β ∈ good e F S t₂) (hr : SeenIn e F t₂ β (rightArc e t₂)) :
    ∀ᶠ t in 𝓝[<] S, OnArc e F S t (Icc α β) (rightArc e t) := by
  filter_upwards [Ioo_mem_nhdsLT (max_lt ht₁ ht₂)] with t ht
  have h1 := (le_max_left t₁ t₂).trans_lt ht.1
  have h2 := (le_max_right t₁ t₂).trans_lt ht.1
  obtain ⟨hG, θ, hθc, hθm, hθ⟩ := arc_theta h ht.2 hαβ hlen
    fun u hu => k3 e F S t₁ t h h1.le ht.2 (hg u hu)
  have hβI := right_mem_Icc.2 hαβ
  have h3 := lt_cut (hθ β hβI).1 (hθ β hβI).2.1 ((hL e F S t₂ t β h hc h2 ht.2 hβ).2.1 hr)
  refine ⟨hG, fun u => θ u - e.U t, hθc.sub continuousOn_const,
    fun a ha b hb hab => sub_lt_sub_right (hθm ha hb hab) _,
    fun u hu => ⟨?_, (hθ u hu).2.1, (hθ u hu).2.2⟩⟩
  have h4 := (hθm.monotoneOn hu hβI hu.2).trans_lt h3
  have h5 := (hθ u hu).1.1
  unfold PlaneRay.cut at h4
  exact ⟨by linarith, by linarith⟩

/-- If the first point of an arc is seen on the left, so is the arc, at all later times. -/
theorem left_arc (hα : cis α ∈ good e F S t₂) (hl : SeenIn e F t₂ α (leftArc e t₂)) :
    ∀ᶠ t in 𝓝[<] S, OnArc e F S t (Icc α β) (leftArc e t) := by
  filter_upwards [Ioo_mem_nhdsLT (max_lt ht₁ ht₂)] with t ht
  have h1 := (le_max_left t₁ t₂).trans_lt ht.1
  have h2 := (le_max_right t₁ t₂).trans_lt ht.1
  obtain ⟨hG, θ, hθc, hθm, hθ⟩ := arc_theta h ht.2 hαβ hlen
    fun u hu => k3 e F S t₁ t h h1.le ht.2 (hg u hu)
  have hαI := left_mem_Icc.2 hαβ
  have h3 := cut_lt (hθ α hαI).1 (hθ α hαI).2.1 ((hL e F S t₂ t α h hc h2 ht.2 hα).1 hl)
  refine ⟨hG, fun u => θ u - fullTurn - e.U t,
    (hθc.sub continuousOn_const).sub continuousOn_const,
    fun a ha b hb hab => sub_lt_sub_right (sub_lt_sub_right (hθm ha hb hab) _) _,
    fun u hu => ⟨left_mem (hθ u hu).1.2 (h3.trans_le (hθm.monotoneOn hαI hu hu.1)), ?_, ?_⟩⟩
  · rw [cis_left]; exact (hθ u hu).2.1
  · rw [cis_left]; exact (hθ u hu).2.2

end Arcs

theorem theoremA_of (h6 : K6) (hL : Labels) : TheoremA := by
  intro e s V F hadm hV hF
  obtain ⟨hSs, h⟩ := atCutOf e s V F hadm.1 hV hF
  set S := e.loss (F 0)
  have hc : e.coherentTo S := fun a b hab hb => hadm.2 a b hab (hb.trans hSs)
  obtain ⟨uP, huP, hFP, hgood, -, -⟩ := h6 e F S h
  -- all points of the circle but the closing end are good in the end
  have hpt : ∀ α β, uP < α → β < uP + fullTurn → ∃ t < S, ∀ u ∈ Icc α β, cis u ∈ good e F S t :=
    fun α β hα hβ => common_time h fun u hu => hgood _ (cis_on_circle u)
      (cis_ne (hα.trans_le hu.1) (hu.2.trans_lt hβ))
  set R : Set ℝ := {u | u ∈ Ioo uP (uP + fullTurn) ∧
    ∃ t < S, cis u ∈ good e F S t ∧ SeenIn e F t u (rightArc e t)} with hR
  have hbdd : BddAbove (insert uP R) := ⟨uP + fullTurn, by
    rintro x (rfl | hx)
    · linarith [fullTurn_pos]
    · exact hx.1.2.le⟩
  set m := sSup (insert uP R) with hm
  have hm1 : uP ≤ m := le_csSup hbdd (mem_insert _ _)
  have hm2 : m ≤ uP + fullTurn := csSup_le (insert_nonempty _ _) (by
    rintro x (rfl | hx)
    · linarith [fullTurn_pos]
    · exact hx.1.2.le)
  have hRm : ∀ u ∈ R, u ≤ m := fun u hu => le_csSup hbdd (mem_insert_of_mem _ hu)
  have hlt : ∀ u, uP < u → u < m → ∃ r ∈ R, u < r := fun u hu hum => by
    obtain ⟨r, hr, hur⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) hum
    rcases hr with rfl | hr
    · exact absurd hur hu.not_gt
    · exact ⟨r, hr, hur⟩
  have hright : ∀ α β, uP < α → α ≤ β → β < m →
      ∀ᶠ t in 𝓝[<] S, OnArc e F S t (Icc α β) (rightArc e t) := fun α β hα hαβ hβ => by
    obtain ⟨r, ⟨hrI, t₂, ht₂, hrg, hrs⟩, hβr⟩ := hlt β (hα.trans_le hαβ) hβ
    obtain ⟨t₁, ht₁, hg⟩ := hpt α r hα hrI.2
    filter_upwards [right_arc h hc hL (hαβ.trans hβr.le) (by linarith [hrI.2]) ht₁ ht₂ hg hrg hrs]
      with t ht using ht.mono (Icc_subset_Icc_right hβr.le)
  refine ⟨uP, huP, m, hFP, ⟨hm1, hm2⟩, hright, fun α β hα hαβ hβ => ?_, fun hmI => ?_⟩
  · obtain ⟨α', hα'm, hα'α⟩ := exists_between hα
    have hα' := hm1.trans_lt hα'm
    obtain ⟨t₁, ht₁, hg⟩ := hpt α' β hα' hβ
    obtain ⟨-, θ, -, hθm, hθ⟩ := arc_theta h ht₁ (hα'α.le.trans hαβ) (by linarith) hg
    have hI' : α' ∈ Icc α' β := left_mem_Icc.2 (hα'α.le.trans hαβ)
    have hI : α ∈ Icc α' β := ⟨hα'α.le, hαβ⟩
    have h1 : e.cut t₁ ≤ θ α' := not_lt.1 fun h1 => absurd (hRm α'
      ⟨⟨hα', by linarith⟩, t₁, ht₁, hg _ hI', seen_right (hθ _ hI').1.1 (hθ _ hI').2.1 h1⟩)
      hα'm.not_ge
    exact left_arc h hc hL hαβ (by linarith) ht₁ ht₁
      (fun u hu => hg u ⟨hα'α.le.trans hu.1, hu.2⟩) (hg _ hI)
      (seen_left (hθ _ hI).1.2 (hθ _ hI).2.1 (h1.trans_lt (hθm hI' hI hα'α)))
  · obtain ⟨a, ha, ham⟩ := exists_between hmI.1
    obtain ⟨b, hmb, hb⟩ := exists_between hmI.2
    obtain ⟨t₁, ht₁, hg⟩ := hpt a b ha hb
    filter_upwards [Ioo_mem_nhdsLT ht₁] with t ht
    have hgt : ∀ u ∈ Icc a b, cis u ∈ good e F S t :=
      fun u hu => k3 e F S t₁ t h ht.1.le ht.2 (hg u hu)
    obtain ⟨-, θ, hθc, -, hθ⟩ := arc_theta h ht.2 (ham.trans hmb).le (by linarith) hgt
    have hmem : m ∈ Icc a b := ⟨ham.le, hmb.le⟩
    have hcm : ContinuousAt θ m := (hθc m hmem).continuousAt (Icc_mem_nhds ham hmb)
    have h1 : θ m = e.cut t := by
      rcases lt_trichotomy (θ m) (e.cut t) with h1 | h1 | h1
      · -- a point after `m` would be on the right
        obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((((hcm.tendsto.eventually_lt_const h1).and
          (Iio_mem_nhds hmb)).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi m))).exists
        have huI : u ∈ Icc a b := ⟨ham.le.trans (le_of_lt hu3), le_of_lt hu2⟩
        exact absurd (hRm u ⟨⟨ha.trans_le huI.1, huI.2.trans_lt hb⟩, t, ht.2, hgt u huI,
          seen_right (hθ u huI).1.1 (hθ u huI).2.1 hu1⟩) (not_le.2 hu3)
      · exact h1
      · -- a point before `m` would be on both sides
        obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((((hcm.tendsto.eventually_const_lt h1).and
          (Ioi_mem_nhds ham)).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Iio m))).exists
        have huI : u ∈ Icc a b := ⟨le_of_lt hu2, (le_of_lt hu3).trans hmb.le⟩
        have hl := seen_left (hθ u huI).1.2 (hθ u huI).2.1 hu1
        obtain ⟨t', ht', ht'I⟩ := ((hright u u (ha.trans hu2) le_rfl hu3).and
          (Ioo_mem_nhdsLT ht.2)).exists
        exact (not_both ((hL e F S t t' u h hc ht'I.1 ht'I.2 (hgt u huI)).1 hl)
          (ht'.seen ⟨le_rfl, le_rfl⟩)).elim
    have h2 := (hθ m hmem).2.1
    rw [h1] at h2
    have h3 : cis (-e.U t - e.X t) = cis (e.cut t - e.U t) := by
      rw [← cis_add_turn (-e.U t - e.X t)]; congr 1; unfold PlaneRay.cut; ring
    rw [h3]; exact h2

end IGBlueprint.PrintedIV.Cutoff
