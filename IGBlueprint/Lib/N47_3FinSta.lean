import IGBlueprint.Lib.N47_3FinWrd
import IGBlueprint.Lib.N59_1FinInr

/-!
# Node 47.3, `ContStep`: a letter which starts at an interior tip

`Run.fresh`: a letter which is held for ever starts at an interior tip with a fresh strand. `start_in`: two such letters with the same angle and the same
word at the tip go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead seen Flow arc_run arc_image inj_path half_val Loaded)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open QuantumZipper (Hbar)

local notation "𝕀" => unitInterval

/-- **Near an interior meeting point the seen points are the same.** -/
theorem seen_near {A B S S' : Curve} {t v : ℝ} (hA : A.Simple) (hB : B.Simple) (h : Meet A B t v) (ht : t ≤ 1) (hv : v ≤ 1)
    (hS : A.run t ∉ S.trace) (hS' : B.run v ∉ S'.trace) (hH : A.run t ∈ half) :
    ∃ ρ > 0, ∀ z ∈ ball (value (A.run t)) ρ, z ∈ seen S A t ↔ z ∈ seen S' B v := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  have hr := (arc_run h).2
  have hi := arc_image ha.1 ha.2.le ht hb.1 hb.2.le hv h
  have key : ∀ {A S : Curve} {t a : ℝ}, A.Simple → A.run t ∉ S.trace → a ∈ Ico 0 t → t ≤ 1 → A.run t ∈ half →
      ∀ᶠ z in 𝓝 (value (A.run t)), z ∈ seen S A t ↔ pt z ∈ A.run '' Icc a t := by
    intro A S t a hA hS ha ht hH
    have hK : IsClosed (S.trace ∪ A.run '' Icc 0 a) :=
      ((N4_1.isCompact_trace S).union (isCompact_Icc.image (N17_2Window.continuous_run A))).isClosed
    have hn : A.run t ∉ S.trace ∪ A.run '' Icc 0 a := by
      rintro (h1 | ⟨x, hx, h1⟩)
      · exact hS h1
      · have := hA ⟨hx.1, hx.2.trans (ha.2.le.trans ht)⟩ ⟨ha.1.trans ha.2.le, ht⟩ h1
        linarith [hx.2, ha.2]
    have h1 : ∀ᶠ z in 𝓝 (value (A.run t)), pt z ∈ (S.trace ∪ A.run '' Icc 0 a)ᶜ :=
      (OnePoint.continuous_coe.tendsto (value (A.run t))).eventually (hK.isOpen_compl.mem_nhds (by
        have := half_val hH
        show pt (value (A.run t)) ∈ _
        rw [this]; exact hn))
    filter_upwards [h1] with z hz
    show pt z ∈ S.trace ∪ (A.part 0 t).trace ↔ _
    rw [N15_1.trace_part A le_rfl (ha.1.trans ha.2.le) ht, ← Icc_union_Icc_eq_Icc ha.1 ha.2.le, image_union, ← union_assoc]
    exact ⟨fun h => h.resolve_left hz, Or.inr⟩
  have h1 := key hA hS ha ht hH
  have h2 := key hB hS' hb hv (hr ▸ hH)
  rw [← hr] at h2
  obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  exact ⟨ρ, hρ, fun z hz => by rw [(h3 z hz).1, (h3 z hz).2, hi]⟩

variable {k : ℝ} {C : Set Sample} {b : Steps} {r r' : ℝ} {v v' : BoundaryPlan} {c c' : Outward} {ω : HField} {m m' n n' N N' : ℕ} {i i' : BoundaryTurn}
  {τ τ' : ℝ}

theorem cha_tip (ht : Time k r v c N n τ) (h : Prg k C b r v c ω) (hd : (runOf k v c n).state.done = false) :
    (way k r v c N).run τ = translate (r : ℂ) (cha k v c n (pt 0)) := by
  rw [ht.run h, ← ((h.st n).live hd).1.geo.tip]; rfl

theorem stem_pole (h : Prg k C b r v c ω) : pole ∉ (stem r c).trace := by
  have hS : (stem r c).trace = translate (r : ℂ) '' c.state.past.trace :=
    N19_2.trace_map_eq h.fit.geo.sub (N5_2.continuous_translate _).continuousOn
  rw [hS]
  rintro ⟨p, hp, h1⟩
  have h2 : p = pole := N47_2Fin.Pie.tr_inj r (h1.trans (show translate (r : ℂ) pole = pole from rfl).symm)
  exact h.fit.geo.fin (h2 ▸ hp)

/-- **A letter which starts at an interior tip.** -/
theorem Run.fresh (H : Run k C b r v c ω N m i) (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = m) (hn : n < N)
    (h1 : Time k r v c N n τ) (h0 : 0 < τ) (hH : (way k r v c N).run τ ∈ half) :
    ∃ q ∈ Ioc τ 1, Fresh C k (shift ω (i.θ * chi k)) r (seen (stem r c) (way k r v c N) τ) (way k r v c N) τ q (value ((way k r v c N).run τ))
      (turnW k (runOf k v c n).state.w (i.θ - (runOf k v c n).state.last)) := by
  obtain ⟨q, f, θ, ha⟩ := H.prg.exists_at hd
  obtain ⟨τ', h2⟩ := H.prg.exists_time (r := r) (Nat.succ_le_of_lt hn)
  have ht1 : τ < 1 := lt_of_le_of_ne h1.mem.2 fun e => by
    have h3 : (way k r v c N).run τ = pole := by rw [e]; exact H.finish
    exact N42_1Fin.pole_not_half (h3 ▸ hH)
  have hr : (runOf k v c n).state.runs k i.θ := by
    refine ⟨hd, ready_of c H.prg.hk ha.fit ?_ H.mem⟩
    rw [← ha.fit.geo.tip]
    exact half_of_translate (cha_tip h1 H.prg hd ▸ hH)
  obtain ⟨κ, hF, hm⟩ := H.flow_stage hd hidx hr ha h1 h2
  have hlt : τ < τ' := hF.clk.lt_end
  obtain ⟨γ, R, hT⟩ := tipArc_seen (S := stem r c) H.simple (stem_pole H.prg) H.finish ⟨h0, ht1⟩ fun s hs => H.off hs
  have hsl := hF.pos.slit
  have haH : value ((way k r v c N).run τ) ∈ IGBlueprint.H := by
    have := half_val hH
    exact N59_2Fin.mem_half.1 (by rw [this]; exact hH)
  refine ⟨τ', ⟨hlt, h2.mem.2⟩, f, θ, _, _, translate (r : ℂ) ∘ cha k v c n, hsl, hF.test.self, rfl, ?_, N4_1.trace_path_subset hF.test.reg.gen,
    fun z hz => (hF.pos.eq z hz).symm, (N5_2.continuous_translate _).comp_continuousOn hF.pos.fit.geo.cont, inj_path H.prg.hk hF.pos hF.ok, hm, fun x hx => ?_,
    slit_cover hsl hT haH⟩
  · have := N4_3Start.path_start hF.test.reg.gen; rw [this]; rfl
  · exact slit_one hsl hT haH hx (by rw [Complex.ofReal_zero]; exact hsl.tip)

/-- **Two letters with the same angle which start at one interior tip.** -/
theorem start_in {C₀ : Set Sample} {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
    {Q : DiskRadii → (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
    (hL : Loaded k C₀ G Q E) (hC : C ⊆ C₀) (H : Run k C b r v c ω N m i) (H' : Run k C b r' v' c' ω N' m' i') (hθ : i'.θ = i.θ)
    (hd : (runOf k v c n).state.done = false) (hidx : (runOf k v c n).index = m) (hn : n < N)
    (hd' : (runOf k v' c' n').state.done = false) (hidx' : (runOf k v' c' n').index = m') (hn' : n' < N')
    (h1 : Time k r v c N n τ) (h1' : Time k r' v' c' N' n' τ') (h0 : 0 < τ) (h0' : 0 < τ') (hm : Meet (way k r v c N) (way k r' v' c' N') τ τ')
    (hH : (way k r v c N).run τ ∈ half)
    (hw : ∀ σ : Side, (turnW k (runOf k v c n).state.w (i.θ - (runOf k v c n).state.last)).cum σ 0 =
      (turnW k (runOf k v' c' n').state.w (i.θ - (runOf k v' c' n').state.last)).cum σ 0) :
    Ahead (way k r v c N) (way k r' v' c' N') τ τ' := by
  have hrun := hm.run
  have mono : ∀ {g : HField} {r : ℝ} {T : Set ℂ} {A : Curve} {t q : ℝ} {a : ℂ} {w : Word}, Fresh C k g r T A t q a w → Fresh C₀ k g r T A t q a w := by
    rintro g r T A t q a w ⟨f, θ, c, h, F, h1, h2, h3⟩
    exact ⟨f, θ, c, h, F, h1, hC h2, h3⟩
  obtain ⟨q, hq, R⟩ := H.fresh hd hidx hn h1 h0 hH
  obtain ⟨p, hp, R'⟩ := H'.fresh hd' hidx' hn' h1' h0' (hrun ▸ hH)
  have ht : τ ∈ Ioo (0 : ℝ) 1 := ⟨h0, hq.1.trans_le hq.2⟩
  have hv : τ' ∈ Ioo (0 : ℝ) 1 := ⟨h0', hp.1.trans_le hp.2⟩
  obtain ⟨ρ, hρ, hT⟩ := seen_near H.simple H'.simple hm ht.2.le hv.2.le (H.off ht) (H'.off hv) hH
  rw [hθ, ← hrun] at R'
  have haH : value ((way k r v c N).run τ) ∈ IGBlueprint.H := by
    have := half_val hH
    exact N59_2Fin.mem_half.1 (by rw [this]; exact hH)
  exact inner_go H.prg.hk hL H.simple H'.simple ht hv hm haH hρ hT hq hp hw (mono R) (mono R')

end IGBlueprint.Lib.N47_3Fin
