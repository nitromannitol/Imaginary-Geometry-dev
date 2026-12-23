import IGBlueprint.Lib.N65_3FinTai
import IGBlueprint.Lib.N60_3FinTai
import IGBlueprint.Lib.N60_1FinAsm

/-!
# Node 65.3: short pieces of the old bank are in one flow stage (`TailStep`)

`rest_word`: the old bank behind the point is, from any positive time on, the end of the front of an early comparison.
`stage_of`: so a piece in the open half-plane contains a piece of one flow stage of the word of this comparison.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (join_split run_cont part_start part_finish part_tr part_all part_map join_adj)
open IGBlueprint.Lib.N62_7Fin (exists_clocked Clocked)
open IGBlueprint.Lib.N47_2Fin (part_of mem0 mem1 Seen exists_seen)

local notation "I" => unitInterval

/-- A part of the end of a curve which starts later is a later end. -/
theorem end_end (c : Curve) {τ t : ℝ} (hτ : τ ∈ I) (ht : t ∈ Ioo (0 : ℝ) 1) (hne : (c.part τ 1).run t ≠ (c.part τ 1).run 1) :
    ∃ x ∈ Ioo (0 : ℝ) 1, (c.part τ 1).part t 1 = c.part x 1 := by
  obtain ⟨κ, k0, k1, ks, -, -, hk⟩ := sub_clock c τ 1
  obtain ⟨a, ha, rfl⟩ := ks (Ioo_subset_Icc_self ht)
  have ha0 : a ≠ 0 := by rintro rfl; rw [k0] at ht; exact lt_irrefl _ ht.1
  have ha1 : a ≠ 1 := by rintro rfl; rw [k1] at ht; exact lt_irrefl _ ht.2
  have h0 : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
  have h1 : a < 1 := lt_of_le_of_ne ha.2 ha1
  have hτ1 : τ ≠ 1 := by
    rintro rfl
    refine hne ?_
    have h3 : ∀ x ∈ I, (c.part 1 1).run x = c.run 1 := fun x hx => by
      have h4 : (c.part 1 1).run x ∈ (c.part 1 1).trace := ⟨x, hx, rfl⟩
      rw [part_tr c zero_le_one le_rfl le_rfl, Icc_self, image_singleton] at h4
      exact h4
    rw [h3 _ (Ioo_subset_Icc_self ht), h3 1 mem1]
  have h2 : τ < 1 := lt_of_le_of_ne hτ.2 hτ1
  refine ⟨τ + (1 - τ) * a, ⟨by nlinarith [hτ.1], by nlinarith⟩, ?_⟩
  have := hk a 1 ha.1 ha.2 le_rfl
  rw [k1] at this
  rw [this]; congr 1; ring

variable {d : Fusion}

/-- The old bank behind the point is an end of an old bank. -/
theorem rest_old (h : glue d) (e : Side) : ∃ τ ∈ I, rest d e = (oldBanks d (col d e)).part τ 1 := by
  cases e with
  | left =>
    refine ⟨0, mem0, ?_⟩
    rw [part_all]
    show oldBanks d (Fusion.side d).opp = oldBanks d ((Fusion.side d).orient .left)
    cases Fusion.side d <;> rfl
  | right =>
    have hc : col d .right = Fusion.side d := by
      show (Fusion.side d).orient .right = _
      cases Fusion.side d <;> rfl
    rw [hc]
    show ∃ τ ∈ I, (ahead d).join (tl d) = _
    have e1 : oldBanks d (Fusion.side d) = (lap d).join (tl d) := h.2.2.1.2.2.2.2.2.2.2.1
    have e2 : (lap d).finish = (tl d).start := h.2.2.1.2.2.2.1.trans (tl_start h).symm
    obtain ⟨θ, hθ, j1, j2⟩ := join_split e2
    rw [← e1] at j1 j2
    have e3 : lap d = (back d).rev.join (ahead d) := h.2.2.2.2.1
    have e4 : (back d).rev.finish = (ahead d).start := by
      have h1 := lapArc_ends (lapOf (foot d)) 0
      have h2 := N7_4Fin.map_facts' ((upp_cont h).mono (lapArc_cl (lapOf (foot d)) 0))
      have h3 : (back d).start = joint d := h2.1.trans (by
        rw [show (lapArc (lapOf (foot d)) 0).run 0 = _ from h1.2.1, foot_lap h]; rfl)
      rw [(ahead_ends h).1, ← h3]
      exact N31_6.finish_rev _
    obtain ⟨θ', hθ', -, j4⟩ := join_split e4
    rw [← e3] at j4
    obtain ⟨κ, k0, k1, ks, -, -, hk⟩ := sub_clock (oldBanks d (Fusion.side d)) 0 θ
    obtain ⟨a, ha, rfl⟩ := ks hθ'
    have h5 := hk a 1 ha.1 ha.2 le_rfl
    rw [k1, j1, j4, show 0 + (θ - 0) * (1 : ℝ) = θ by ring] at h5
    have h6 : 0 + (θ - 0) * a ≤ θ := by nlinarith [hθ.1, ha.2]
    refine ⟨0 + (θ - 0) * a, ⟨by nlinarith [hθ.1, ha.1], h6.trans hθ.2⟩, ?_⟩
    rw [h5]
    conv_lhs => rw [← j2]
    exact join_adj _ h6 hθ.2

theorem out_in (u : ℂ) : coverOut u = exchange ∘ coverIn u := rfl

/-- **An old bank from a positive time on is the end of the front of an early comparison.** -/
theorem old_word (hu : d.u ∈ H) (h : glue d) (ℓ : Side) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ c ∈ radialComparisons d.K d.w d.u, before d c ∧
      ((c.front d.K d.w d.g ℓ).Simple → ∃ p ∈ I, ((oldBanks d ℓ).part x 1).map (coverOut d.u) = (c.front d.K d.w d.g ℓ).part p 1) := by
  obtain ⟨c, hc, hb, p, hp, e3⟩ := h.2.2.2.1 ℓ x hx
  refine ⟨c, hc, hb, fun hF => ?_⟩
  set F := c.front d.K d.w d.g ℓ with hFd
  have hE := N17_2Rev.continuous_exchange
  obtain ⟨σ, hσ⟩ := exists_seen (c := F) (Φ := exchange) hE.continuousOn N47_2Fin.turn_exchange.inj.injOn
  obtain ⟨q, hq, rfl⟩ := hσ.surj hp
  have e4 := hσ.part hq mem1 hq.2
  rw [hσ.one] at e4
  have e5 : ((oldBanks d ℓ).part x 1).map (coverIn d.u) = (F.part q 1).map exchange := e3.symm.trans e4
  refine ⟨q, hq, ?_⟩
  have hO : ContinuousOn (coverOut d.u) ((oldBanks d ℓ).trace) := fun p hp =>
    (N59_2Fin.continuousAt_coverOut hu fun e' => old_nz h ℓ (e' ▸ hp)).continuousWithinAt
  have hee : coverIn d.u = exchange ∘ coverOut d.u := by
    rw [out_in]; funext p; exact (N3_2.exchange_exchange _).symm
  have hO' : ContinuousOn (coverIn d.u) ((oldBanks d ℓ).trace) := by
    rw [hee]; exact hE.comp_continuousOn hO
  rw [part_map hx.1.le hx.2.le le_rfl hO]
  have e6 := congrArg (fun c : Curve => c.map exchange) e5
  rw [part_map hx.1.le hx.2.le le_rfl hO', part_map hq.1 hq.2 le_rfl hE.continuousOn] at e6
  have ha : ∀ {x : ℝ}, x ∈ I → ∀ s ∈ I, x + (1 - x) * s ∈ I := fun hx s hs =>
    ⟨by nlinarith [hx.1, hx.2, hs.1], by nlinarith [hx.1, hx.2, hs.2]⟩
  have c1 : ContinuousOn (fun s => coverIn d.u ((oldBanks d ℓ).run (x + (1 - x) * s))) I :=
    hO'.comp ((run_cont _).comp (by fun_prop)).continuousOn fun s hs => ⟨_, ha (Ioo_subset_Icc_self hx) s hs, rfl⟩
  have c2 : ContinuousOn (fun s => exchange (F.run (q + (1 - q) * s))) I :=
    (hE.comp ((run_cont _).comp (by fun_prop))).continuousOn
  rw [N62_7Fin.map_ofFun c1 (hE.comp_continuousOn c1), N62_7Fin.map_ofFun c2 (hE.comp_continuousOn c2)] at e6
  refine Eq.trans ?_ (e6.trans ?_)
  · rfl
  · show Curve.ofFun _ = Curve.ofFun _
    congr 1; funext s; exact N3_2.exchange_exchange _

/-- **The old bank behind the point is the end of the front of an early comparison.** -/
theorem rest_word (hu : d.u ∈ H) (h : glue d) (e : Side) (hs : (rest d e).Simple) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ c ∈ radialComparisons d.K d.w d.u, before d c ∧
      ((c.front d.K d.w d.g (col d e)).Simple → ∃ p ∈ I, ((rest d e).part t 1).map (coverOut d.u) = (c.front d.K d.w d.g (col d e)).part p 1) := by
  obtain ⟨τ, hτ, e1⟩ := rest_old h e
  obtain ⟨x, hx, e2⟩ := end_end (oldBanks d (col d e)) hτ ht (by
    rw [← e1]; exact fun e => ht.2.ne (hs (Ioo_subset_Icc_self ht) mem1 e))
  rw [e1, e2]
  exact old_word hu h _ hx

/-- **The clocks.** The image `S` of `W` from the time `t` on is the end of `F`, `F` is the image of `P`, and the image of `W` is in the open
half-plane until the time `r`. A property of small pieces of `P` in `half` goes over to `W`. -/
theorem clocks {W F P : Curve} {Φ Ψ : SphereMap} {t r p : ℝ} (ht : 0 < t) (htr : t < r) (hr : r < 1) (hp : p ∈ I)
    (hΦ : ContinuousOn Φ W.trace) (hin : InjOn (Φ ∘ W.run) (Icc t r)) (hhalf : ∀ z ∈ Icc t r, Φ (W.run z) ∈ half)
    (hF : F.Simple) (hS : (W.part t 1).map Φ = F.part p 1) {σ : ℝ → ℝ} (hσ : Seen P F Ψ σ) :
    ∃ x y, 0 < x ∧ x < y ∧ y < 1 ∧ (∀ z ∈ Icc x y, Ψ (P.run z) ∈ half) ∧
      ∀ x' y', x ≤ x' → x' < y' → y' ≤ y → ∃ a b, 0 < a ∧ a < b ∧ b ≤ r ∧ (W.part a b).map Φ = (P.part x' y').map Ψ := by
  have ht1 : t < 1 := htr.trans hr
  have hd : 0 < 1 - t := by linarith
  have mt : ∀ s ∈ I, t + (1 - t) * s ∈ I := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hc1 : ContinuousOn (fun s => Φ (W.run (t + (1 - t) * s))) I :=
    hΦ.comp ((run_cont W).comp (by fun_prop)).continuousOn fun s hs => ⟨_, mt s hs, rfl⟩
  obtain ⟨κ, hκ⟩ := exists_clocked hc1
  obtain ⟨ν, hν⟩ := exists_clocked (F := fun s => F.run (p + (1 - p) * s)) ((run_cont F).comp (by fun_prop)).continuousOn
  have hSe : (Curve.ofFun fun s => Φ (W.run (t + (1 - t) * s))) = F.part p 1 := (part_map ht.le ht1.le le_rfl hΦ).symm.trans hS
  set S := F.part p 1 with hSd
  have hκr : ∀ s ∈ I, S.run (κ s) = Φ (W.run (t + (1 - t) * s)) := fun s hs => by rw [← hSe]; exact hκ.run s hs
  have hνr : ∀ s ∈ I, S.run (ν s) = F.run (p + (1 - p) * s) := hν.run
  set ρ := (r - t) / (1 - t) with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) hd
  have hρ1 : ρ < 1 := (div_lt_one hd).2 (by linarith)
  have hρr : t + (1 - t) * ρ = r := by rw [hρ, mul_div_cancel₀ _ hd.ne']; ring
  have hρI : ρ ∈ I := ⟨hρ0.le, hρ1.le⟩
  have hκρ : 0 < κ ρ := by
    refine lt_of_le_of_ne (hκ.maps hρI).1 fun e => ?_
    have h1 := hκr ρ hρI
    have h2 := hκr 0 mem0
    rw [← e, hρr] at h1
    rw [hκ.zero, h1, mul_zero, add_zero] at h2
    exact htr.ne' (hin ⟨htr.le, le_rfl⟩ ⟨le_rfl, htr.le⟩ h2)
  have hκρ1 := (hκ.maps hρI).2
  obtain ⟨b1, hb1, e1⟩ := hν.surj (show κ ρ / 3 ∈ I from ⟨by linarith, by linarith⟩)
  obtain ⟨b2, hb2, e2⟩ := hν.surj (show κ ρ / 2 ∈ I from ⟨by linarith, by linarith⟩)
  have hb12 : b1 < b2 := by
    by_contra h
    have := hν.mono hb2 hb1 (not_lt.1 h)
    linarith
  have hb0 : 0 < b1 := lt_of_le_of_ne hb1.1 (by rintro rfl; rw [hν.zero] at e1; linarith)
  have hb21 : b2 < 1 := lt_of_le_of_ne hb2.2 (by rintro rfl; rw [hν.one] at e2; linarith)
  have hp1 : p ≠ 1 := by
    rintro rfl
    have h1 := hκr ρ hρI
    have h2 := hκr 0 mem0
    have h3 : ∀ x ∈ I, S.run x = F.run 1 := fun x hx => by
      have h4 : S.run x ∈ S.trace := ⟨x, hx, rfl⟩
      rw [hSd, part_tr F zero_le_one le_rfl le_rfl, Icc_self, image_singleton] at h4
      exact h4
    rw [h3 _ (hκ.maps hρI), hρr] at h1
    rw [h3 _ (hκ.maps mem0), mul_zero, add_zero] at h2
    exact htr.ne' (hin ⟨htr.le, le_rfl⟩ ⟨le_rfl, htr.le⟩ (h1.symm.trans h2))
  have hp1' : 0 < 1 - p := by have := lt_of_le_of_ne hp.2 hp1; linarith
  have mp : ∀ s ∈ I, p + (1 - p) * s ∈ I := fun s hs => ⟨by nlinarith [hs.1, hp.1], by nlinarith [hs.2]⟩
  obtain ⟨x, hx, ex⟩ := hσ.surj (mp b1 hb1)
  obtain ⟨y, hy, ey⟩ := hσ.surj (mp b2 hb2)
  have hxy : x < y := (hσ.mono.lt_iff_lt hx hy).1 (by rw [ex, ey]; nlinarith)
  have hx0 : 0 < x := (hσ.mono.lt_iff_lt mem0 hx).1 (by rw [ex, hσ.zero]; nlinarith [hp.1])
  have hy1 : y < 1 := (hσ.mono.lt_iff_lt hy mem1).1 (by rw [ey, hσ.one]; nlinarith)
  have back : ∀ z ∈ Icc x y, ∃ β ∈ Icc b1 b2, p + (1 - p) * β = σ z := fun z hz => by
    have hzI : z ∈ I := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
    have h1 := (hσ.mono.le_iff_le hx hzI).2 hz.1
    have h2 := (hσ.mono.le_iff_le hzI hy).2 hz.2
    rw [ex] at h1; rw [ey] at h2
    exact ⟨(σ z - p) / (1 - p), ⟨(le_div_iff₀ hp1').2 (by linarith), (div_le_iff₀ hp1').2 (by linarith)⟩, by
      rw [mul_div_cancel₀ _ hp1'.ne']; ring⟩
  have lift : ∀ β ∈ Icc b1 b2, ∃ α ∈ I, α < ρ ∧ κ α = ν β := fun β hβ => by
    have hβI : β ∈ I := ⟨hb1.1.trans hβ.1, hβ.2.trans hb2.2⟩
    obtain ⟨α, hα, e⟩ := hκ.surj (hν.maps hβI)
    refine ⟨α, hα, ?_, e⟩
    by_contra h
    have h1 := hκ.mono hρI hα (not_lt.1 h)
    have h2 := hν.mono hβI hb2 hβ.2
    linarith
  refine ⟨x, y, hx0, hxy, hy1, fun z hz => ?_, fun x' y' h1 h2 h3 => ?_⟩
  · obtain ⟨β, hβ, e⟩ := back z hz
    obtain ⟨α, hα, h4, e'⟩ := lift β hβ
    have hβI : β ∈ I := ⟨hb1.1.trans hβ.1, hβ.2.trans hb2.2⟩
    rw [← hσ.run z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩, ← e, ← hνr β hβI, ← e', hκr α hα]
    exact hhalf _ ⟨by nlinarith [hα.1], by nlinarith [hρr]⟩
  · obtain ⟨β1, hβ1, f1⟩ := back x' ⟨h1, h2.le.trans h3⟩
    obtain ⟨β2, hβ2, f2⟩ := back y' ⟨h1.trans h2.le, h3⟩
    have hx' : x' ∈ I := ⟨hx.1.trans h1, (h2.le.trans h3).trans hy.2⟩
    have hy' : y' ∈ I := ⟨hx'.1.trans h2.le, h3.trans hy.2⟩
    have hβ1I : β1 ∈ I := ⟨hb1.1.trans hβ1.1, hβ1.2.trans hb2.2⟩
    have hβ2I : β2 ∈ I := ⟨hb1.1.trans hβ2.1, hβ2.2.trans hb2.2⟩
    have hlt : σ x' < σ y' := hσ.mono hx' hy' h2
    have hβ : β1 < β2 := by by_contra h; nlinarith [not_lt.1 h]
    obtain ⟨α1, hα1, -, g1⟩ := lift β1 hβ1
    obtain ⟨α2, hα2, h4, g2⟩ := lift β2 hβ2
    have hα : α1 < α2 := by
      by_contra h
      have h5 := hκ.mono hα2 hα1 (not_lt.1 h)
      have h6 := hν.mono hβ1I hβ2I hβ.le
      have h7 : S.run (ν β1) = S.run (ν β2) := by rw [← g1, ← g2, le_antisymm (by rw [g1, g2]; exact h6) h5]
      rw [hνr _ hβ1I, hνr _ hβ2I, f1, f2] at h7
      exact hlt.ne (hF (hσ.mem hx') (hσ.mem hy') h7)
    have hα0 : 0 ≤ α1 := hα1.1
    refine ⟨t + (1 - t) * α1, t + (1 - t) * α2, by nlinarith, by nlinarith, by nlinarith [hρr], ?_⟩
    have k1 := part_of (d := S) (G := fun s => Φ (W.run (t + (1 - t) * s))) hα.le (hκ.cont.mono (Icc_subset_Icc hα1.1 hα2.2))
      (hκ.mono.mono (Icc_subset_Icc hα1.1 hα2.2)) fun s hs => hκr s ⟨hα1.1.trans hs.1, hs.2.trans hα2.2⟩
    have k2 := part_of (d := S) (G := fun s => F.run (p + (1 - p) * s)) hβ.le (hν.cont.mono (Icc_subset_Icc hβ1I.1 hβ2I.2))
      (hν.mono.mono (Icc_subset_Icc hβ1I.1 hβ2I.2)) fun s hs => hνr s ⟨hβ1I.1.trans hs.1, hs.2.trans hβ2I.2⟩
    rw [g1, g2] at k1
    have hq2 : t + (1 - t) * α2 ≤ 1 := (mt α2 hα2).2
    rw [part_map (mt α1 hα1).1 (by have := mul_le_mul_of_nonneg_left hα.le hd.le; linarith) hq2 hΦ, ← hσ.part hx' hy' h2.le, ← f1, ← f2]
    have j1 : ∀ s : ℝ, t + (1 - t) * α1 + (t + (1 - t) * α2 - (t + (1 - t) * α1)) * s = t + (1 - t) * (α1 + (α2 - α1) * s) := fun s => by ring
    have j2 : ∀ s : ℝ, p + (1 - p) * (β1 + (β2 - β1) * s) = p + (1 - p) * β1 + (p + (1 - p) * β2 - (p + (1 - p) * β1)) * s := fun s => by ring
    refine Eq.trans (N1_2.ofFun_congr fun s _ => ?_) (k1.symm.trans (k2.trans (N1_2.ofFun_congr fun s _ => ?_)))
    · exact congrArg (fun x => Φ (W.run x)) (j1 s)
    · exact congrArg F.run (j2 s)

end IGBlueprint.Lib.N65_3Fin
