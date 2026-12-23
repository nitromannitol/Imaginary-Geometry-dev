import IGBlueprint.Lib.N49_5FinCar
import IGBlueprint.Lib.N49_5FinFol

/-!
# Node 49.5: the bands of the late labels give a band in the limit

`Seq`: the lifted walks `Z s`, the path `X`, the bands `B n` of `X' n`, and how they are compared by `mv u (v n)`. `carried`: for late labels all
contacts off the target are carried over. `fof`: with cuts in a common window there are good contacts arbitrarily near the target.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_2Fin (band_closed disk_open of_rim rim_of prec_trans)

local notation "I" => unitInterval

/-- A cut of the path is a contact of the band. -/
theorem cut_contact {B : BankPair} {X : Curve} (h : Pre B B.disks X) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hd : Disjoint (X.run '' Ico 0 τ) (X.run '' Ioc τ 1)) : X.run τ ∈ B.contacts := by
  by_contra hn
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  obtain ⟨C, ⟨hC, -, hC2⟩, -⟩ := h.inside _ ⟨⟨τ, hτI, rfl⟩, hn⟩
  have h1 : τ ∈ C.interval X := hC2 ⟨hτI, rfl⟩
  obtain ⟨-, he, hl, hlt, -⟩ := h.tiled.1 C hC
  have hside : ∃ s, X.run τ ∉ (B s).trace := by
    by_contra h2; push Not at h2; exact hn ⟨h2 .left, h2 .right⟩
  obtain ⟨s, hs⟩ := hside
  have hp := hC.2.2.1 s
  have harc : IsPreconnected (B.across C s).trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run _).continuousOn
  have hsub : (B.across C s).trace ⊆ X.run '' Icc 0 τ ∪ X.run '' Icc τ 1 := fun w hw => by
    obtain ⟨t, ht, rfl⟩ := (h.back s).1 (across_sub hC hw)
    rcases le_total t τ with h2 | h2
    · exact Or.inl ⟨t, ⟨ht.1, h2⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨h2, ht.2⟩, rfl⟩
  have hc := N17_2Window.continuous_run X
  have hm := fun p => mem_arc (h.walk s).1 hp (p := p)
  obtain ⟨w, hw, h2, h3⟩ := (isPreconnected_closed_iff.1 harc) _ _ (isCompact_Icc.image hc).isClosed (isCompact_Icc.image hc).isClosed hsub
    ⟨C.enter, (hm _).2 ⟨hp, hp.2.1, hp.2.1, le_rfl⟩, ⟨C.first X, ⟨(first_mem _ _).1, h1.1⟩, first_run he⟩⟩
    ⟨C.leave, (hm _).2 ⟨⟨hp.1, hp.1, le_rfl⟩, hp⟩, ⟨C.last X, ⟨h1.2, (first_mem _ _).2⟩, first_run hl⟩⟩
  obtain ⟨a, ha, rfl⟩ := h2
  obtain ⟨b, hb, e⟩ := h3
  have hne : X.run a ≠ X.run τ := fun e' => hs (e' ▸ across_sub hC hw)
  have ha' : a < τ := lt_of_le_of_ne ha.2 fun e' => hne (by rw [e'])
  have hb' : τ < b := lt_of_le_of_ne hb.1 fun e' => hne (by rw [← e, e'])
  exact disjoint_left.1 hd ⟨a, ⟨ha.1, ha'⟩, rfl⟩ ⟨b, ⟨hb', hb.2⟩, e⟩

/-- The bands of the labels `v n`, the lifted walks `Z s` and the lifted path `X`. -/
structure Seq (u : ℂ) (v : ℕ → ℂ) (Z : BankPair) (X : Curve) (B : ℕ → BankPair) (X' : ℕ → Curve) : Prop where
  hu : u ∈ H
  hv : ∀ n, v n ∈ H
  lim : Tendsto v atTop (𝓝 u)
  bd : ∀ n, Bd (B n) (X' n)
  simple : ∀ s, (Z s).Simple
  start : ∀ s, (Z s).start = pt 0
  finish : ∀ s, (Z s).finish = pole
  up : Up u X
  ups : ∀ n, Up (v n) (X' n)
  split : ∀ n, agreeToSplit half (pt u) (pt (v n)) (X.map (coverIn u)) ((X' n).map (coverIn (v n)))
  near : ∀ s, ∀ κ > 0, ∃ a ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Icc 0 a, siz ((Z s).run t) ≤ κ) ∧ ∀ᶠ n in atTop, ∀ ρ ∈ Icc (0 : ℝ) 1, siz ((B n s).run ρ) ≤ κ ∨
      ∃ t ∈ Icc a 1, (B n s).run ρ = mv u (v n) ((Z s).run t)
  far : ∀ s, ∀ a ∈ Ioo (0 : ℝ) 1, ∃ η, 0 < η ∧ η ≤ 1 ∧ (∀ t ∈ Icc a 1, (Z s).run t ∈ Reg η) ∧ ∀ᶠ n in atTop, Near u (v n) η ∧ Near (v n) u (η / 2) ∧
      ∃ r : ℝ → ℝ, Fol (mv u (v n)) (Z s) (B n s) r a 1 ∧ r 1 = 1 ∧ 0 < r a

namespace Seq

variable {u : ℂ} {v : ℕ → ℂ} {Z : BankPair} {X : Curve} {B : ℕ → BankPair} {X' : ℕ → Curve} (h : Seq u v Z X B X')
include h

/-- **Contacts of the late bands are carried over**, all those behind a fixed time at once. -/
theorem carried {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) : ∃ μ, 0 < μ ∧ μ ≤ 1 ∧ (∀ s, ∀ t ∈ Icc a 1, (Z s).run t ∈ Reg (2 * μ)) ∧ ∀ᶠ n in atTop,
    Near u (v n) (μ / 8) ∧ Near (v n) u (μ / 8) ∧ (∀ s, ∃ r : ℝ → ℝ, Fol (mv u (v n)) (Z s) (B n s) r a 1 ∧ r 1 = 1 ∧ 0 < r a) ∧
    ∀ c' ∈ (B n).contacts, c' ≠ pole → (∀ s, ∃ t ∈ Icc a 1, mv u (v n) ((Z s).run t) = c') → Carried u (v n) μ Z X (B n) (X' n) c' := by
  choose η hη hη1 hreg hev using fun s => h.far s a ha
  set μ := min (η .left) (η .right) / 2 with hμ
  have hm0 : 0 < min (η .left) (η .right) := lt_min (hη _) (hη _)
  have hm : 0 < μ := half_pos hm0
  have hle : ∀ s, 2 * μ ≤ η s := fun s => by
    rw [hμ, mul_div_cancel₀ _ two_ne_zero]; cases s; exacts [min_le_left _ _, min_le_right _ _]
  have hm1 : μ ≤ 1 := by have := hle .left; have := hη1 .left; linarith
  obtain ⟨t, ht, hts⟩ := h.up.small (κ := μ / 8) (by linarith)
  obtain ⟨η', -, -, htr, hfol⟩ := follow h.up h.ups h.lim h.split ht
  have hsup : ∀ s, ∀ t ∈ Icc a 1, (Z s).run t ∈ Reg (2 * μ) := fun s t ht => reg_mono (hle s) (hreg s t ht)
  refine ⟨μ, hm, hm1, hsup, ?_⟩
  filter_upwards [near_ev h.hu h.lim (show 0 < μ / 8 by linarith) (by linarith), hev .left, hev .right, hfol] with n ⟨n1, n2⟩ e1 e2 e3
  have hn := h.hv n
  have he : ∀ s, ∃ r : ℝ → ℝ, Fol (mv u (v n)) (Z s) (B n s) r a 1 ∧ r 1 = 1 ∧ 0 < r a := by
    rintro (_ | _); exacts [e1.2.2, e2.2.2]
  have hne : ∀ s, Near u (v n) (η s) := by rintro (_ | _); exacts [e1.1, e2.1]
  refine ⟨n1, n2, he, fun c' hc hp ht' => ?_⟩
  have hc0 : c' ≠ pt 0 := by
    obtain ⟨t', ht', e⟩ := ht' .left
    rw [← e]; exact mv_ne (hreg _ _ ht').2.1
  have hbd := h.bd n
  have hBs : ∀ s, (B n s).Simple := fun s => (hbd.ord.1 s).1
  -- the walks behind the contact
  have hw : ∀ s, ∃ t' ∈ Icc a 1, ∃ r : ℝ → ℝ, Fol (mv u (v n)) (Z s) (B n s) r t' 1 ∧ r 1 = 1 ∧ r t' = (B n s).firstTime {c'} := fun s => by
    obtain ⟨t', ht', e⟩ := ht' s
    obtain ⟨r, hr, hr1, -⟩ := he s
    refine ⟨t', ht', r, hr.mono' ht'.1 le_rfl, hr1, ?_⟩
    rw [← e, ← hr.run t' ht']
    exact (N15_1.firstTime_run (hBs s) (hr.maps t' ht')).symm
  have hr : ∀ s, ∀ x ∈ Icc ((B n s).firstTime {c'}) 1, (B n s).run x ∈ Reg μ := fun s x hx => by
    obtain ⟨t', ht', r, hr, hr1, hr2⟩ := hw s
    have h1 : x ∈ r '' Icc t' 1 := by rw [hr.image ht'.2, hr2, hr1]; exact hx
    obtain ⟨y, hy, rfl⟩ := h1
    rw [hr.run y hy]
    exact reg_mono (by linarith [hle s]) (mv_reg h.hu hn (hne s) (hreg s y ⟨ht'.1.trans hy.1, hy.2⟩))
  refine hbd.carry hc hc0 hp h.hu hn hm hm1 hr n1 n2 h.up.start h.up.finish h.simple (fun s => ?_) ?_
  · obtain ⟨t', ht', r, hr', hr1, hr2⟩ := hw s
    obtain ⟨r', h1, -, h2, h3⟩ := hr'.symm ht'.2 (Ψ := mv (v n) u) fun y hy => mv_inv h.hu hn (hne s) (hreg s y ⟨ht'.1.trans hy.1, hy.2⟩)
    rw [hr2, hr1] at h1; rw [hr1] at h3
    exact ⟨r', h1, h3⟩
  · obtain ⟨n3, n4, ρ, hρ, hρ0, -⟩ := e3
    obtain ⟨r', h1, -, h2, h3⟩ := hρ.symm ht.1.le (Ψ := mv (v n) u) fun y hy => mv_inv h.hu hn n3 (htr y hy)
    rw [hρ0] at h1 h2
    refine ⟨r', h1.mono' le_rfl ?_, h2⟩
    by_contra hlt
    have hmt : t ∈ Icc 0 t := ⟨ht.1.le, le_rfl⟩
    have h4 := (hbd.out_reg hc hp hm hm1 hr).2 (ρ t) ⟨(hρ.maps t hmt).1, (not_le.1 hlt).le⟩
    rw [hρ.run t hmt] at h4
    have h5 := (siz_mv h.hu n3 (htr t hmt)).2
    have h6 := ((reg_iff hm).1 h4).2
    have h7 := hts t ⟨le_rfl, ht.2.le⟩
    linarith

/-- **Good contacts near the target.** -/
theorem fof (hw : ∀ η > 0, ∃ δ > 0, ∃ᶠ n in atTop, Win δ η (X' n)) : Fof Z X := by
  refine ⟨fun s => ⟨h.simple s, (h.start s).trans h.up.finish.symm, (h.finish s).trans h.up.start.symm⟩, by rw [h.up.finish]; exact h.up.last, h.up.finish, ?_⟩
  intro ε₀ hε₀
  obtain ⟨ε, hε, hεε⟩ : ∃ ε ∈ Ioo (0 : ℝ) 1, ε ≤ ε₀ := ⟨min ε₀ (1 / 2), ⟨lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, min_le_left _ _⟩
  obtain ⟨η₁, hη₁, hη1, hr1⟩ := h.up.reg (t := 1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
  obtain ⟨μ₂, hμ₂, hμ21, hr2, -⟩ := h.carried hε
  set κ := min η₁ (2 * μ₂) / 4 with hκ
  have hκ0 : 0 < κ := by have : 0 < min η₁ (2 * μ₂) := lt_min hη₁ (by linarith); positivity
  have k1 : 4 * κ ≤ η₁ := by have := min_le_left η₁ (2 * μ₂); linarith
  have k2 : 4 * κ ≤ 2 * μ₂ := by have := min_le_right η₁ (2 * μ₂); linarith
  obtain ⟨δ, hδ, hfr⟩ := hw κ hκ0
  choose a ha hsm hev using fun s => h.near s (δ / 2) (half_pos hδ)
  have haI : min (a .left) (a .right) ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (ha _).1 (ha _).1, (min_le_left _ _).trans_lt (ha _).2⟩
  have hale : ∀ s, min (a .left) (a .right) ≤ a s := by rintro (_ | _); exacts [min_le_left _ _, min_le_right _ _]
  obtain ⟨μ, hμ, hμ1, -, hcar⟩ := h.carried haI
  obtain ⟨n, hwin, e1, e2, n1, n2, -, hc⟩ := (hfr.and_eventually ((hev .left).and ((hev .right).and hcar))).exists
  obtain ⟨τ, hτ, hd, hsma, hbig⟩ := hwin
  have hcon := cut_contact (pre_of_ordered (h.bd n).ord) hτ hd
  set c' := X' n |>.run τ with hc'
  have hck : siz c' ≤ κ := hsma τ ⟨le_rfl, hτ.2.le⟩
  have hcp : c' ≠ pole := fun e => by rw [e, siz_pole] at hck; linarith
  have h2 : ∀ s, ∃ t ∈ Icc (min (a .left) (a .right)) 1, mv u (v n) ((Z s).run t) = c' := fun s => by
    obtain ⟨ρ, hρ, e⟩ := contact_on s hcon
    have h3 : siz ((B n s).run ρ) ≤ δ / 2 ∨ ∃ t ∈ Icc (a s) 1, (B n s).run ρ = mv u (v n) ((Z s).run t) := by
      cases s; exacts [e1 ρ hρ, e2 ρ hρ]
    rw [show (B n s).run ρ = c' from e] at h3
    rcases h3 with h3 | ⟨t, ht, h3⟩
    · linarith
    · exact ⟨t, ⟨(hale s).trans ht.1, ht.2⟩, h3.symm⟩
  have hC := hc c' hcon hcp h2
  have hcR : c' ∈ Reg μ := hC.reg (Or.inr (by
    have T := two_of (pre_of_ordered (h.bd n).ord)
    exact (out_rim T hcon ((h.bd n).hf hcp)).2 ⟨.left, hcon.1, hcon.1, le_rfl⟩))
  have n3 := n2.mono (h.hv n) (show μ / 8 ≤ μ by linarith) hμ1
  have hcs : siz (mv (v n) u c') ≤ 2 * κ := (siz_mv (h.hv n) n3 hcR).2.trans (by linarith)
  refine ⟨mv (v n) u c', hC.fine, fun s => ?_, ?_⟩
  · refine lt_of_lt_of_le (not_le.1 fun hle => ?_) hεε
    have h4 := hr2 s _ ⟨hle, (first_mem _ _).2⟩
    rw [first_run (contact_on s hC.fine.good.mem)] at h4
    have := ((reg_iff (by linarith)).1 h4).2
    linarith
  · have h5 : 1 - ε < X.firstTime {mv (v n) u c'} := not_le.1 fun hle => by
      have h4 := hr1 _ ⟨(first_mem _ _).1, hle⟩
      rw [first_run hC.fine.good.vis] at h4
      have := ((reg_iff hη₁).1 h4).2
      linarith
    linarith

end Seq

end IGBlueprint.Lib.N49_5Fin
