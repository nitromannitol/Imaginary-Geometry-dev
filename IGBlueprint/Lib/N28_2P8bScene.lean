import IGBlueprint.Lib.N28_2P8b

/-!
# Node 28.2, persistence: the induction in one scene

`ContactStep`: the statement of P8a, `contact_step`. `exists_rep`: a helper with the angle of the mark follows the conical
ray through a visit near which helpers of this angle persist, and its past avoids a given point. `scene_step`: at a
contact, persistence near the loop time gives persistence at the contact, for every passage. `persist_scene_of`: all
contacts, by induction over the loops, first for the helpers of the scene and then for the given passage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P8

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_5Fin (regions)
open IGBlueprint.Lib.N28_2Fin (IsPath ratC Fine Track)
open IGBlueprint.Lib.N28_2Fin (Followed helper_through matchedIn_iff isOpen_alive low_alive localArc_cont localArc_mem)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

/-- **The step at one contact** (P8a), as a statement. -/
def ContactStep : Prop :=
  ∀ {k : ℝ} (_ : flowing k) {𝒩 : Set Nest} (_ : ∀ N ∈ 𝒩, N.valid) (_ : NestLand 𝒩) {O V : Window}
    (_ : O ≤ V) {h : Fld O} {g : Fld V} (_ : restrictField O g = h) {a c₀ c : Passage} (_ : IsPath a)
    (_ : IsPath c₀) (_ : IsPath c) (_ : SelfLand 𝒩 k h a) (_ : Recurs a) (_ : PairLand 𝒩 k g c₀ c)
    {u t S s y : ℝ} (_ : Contact a u t S s y) (_ : a.pos s ∈ points O) {y₀ y₁ : ℝ} {σ : ℝ → ℝ}
    (_ : y ∈ Ioo y₀ y₁) (_ : Follows a c₀ y₀ y₁ σ) {z₀ z₁ : ℂ} (_ : Seeded c₀ z₀) (_ : Seeded c z₁)
    (_ : z₀ ≠ a.pos s) (_ : z₁ ≠ a.pos s) {v : ℝ} (_ : c.fresh v) (_ : a.pos s = c.pos v)
    (_ : a.matchedIn c k s v), a.matchedOut c k s v

/-! ### The passages of one ray on the sheets -/

section Deck

variable {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ : ℝ}

/-- The positions do not depend on the sheet. -/
theorem pos_deck (m m' : ℤ) : (Passage.fromRay U z γ p θ m).pos = (Passage.fromRay U z γ p θ m').pos := by
  funext t
  show Complex.exp (deck m _) + z = Complex.exp (deck m' _) + z
  rw [N29_1.exp_deck, N29_1.exp_deck]

theorem fresh_deck (h : Fine (around U z) γ) {m m' : ℤ} {s : ℝ} (hf : (Passage.fromRay U z γ p θ m).fresh s) :
    (Passage.fromRay U z γ p θ m').fresh s := by
  refine ⟨h.isPath.arc s hf.2.1.1, hf.2.1, ?_⟩
  have h1 := hf.2.2
  rw [pos_deck m m'] at h1
  exact h1

theorem contact_congr {a b : Passage} (hI : a.I = b.I) (hp : a.pos = b.pos) {u t S s y : ℝ} (h : Contact a u t S s y) :
    Contact b u t S s y := by
  obtain ⟨I, x, α, o⟩ := a
  obtain ⟨I', x', α', o'⟩ := b
  obtain rfl : I = I' := hI
  obtain rfl : x = x' := hp
  exact ⟨⟨⟨h.loop.loop.lt, h.loop.loop.sub, h.loop.loop.base, h.loop.loop.inj, h.loop.loop.past, h.loop.loop.future⟩,
    h.loop.lt, h.loop.mem, h.loop.inj, h.loop.order, h.loop.off⟩, h.mem, h.old, h.eq, h.first⟩

theorem contact_deck {m m' : ℤ} {u t S s y : ℝ} (h : Contact (Passage.fromRay U z γ p θ m) u t S s y) :
    Contact (Passage.fromRay U z γ p θ m') u t S s y :=
  contact_congr (a := Passage.fromRay U z γ p θ m) (b := Passage.fromRay U z γ p θ m') rfl (pos_deck m m') h

theorem ne_seed (h : Fine (around U z) γ) {m : ℤ} {t : ℝ} (ht : t ∈ (Passage.fromRay U z γ p θ m).I) :
    z ≠ (Passage.fromRay U z γ p θ m).pos t := fun he => by
  rw [h.pos_eq ht] at he
  exact h.ne_zero ht (by linear_combination -he)

/-- Every visit in the window of the sheet has a mark. -/
theorem exists_mark {l : Sheet} {O : Window} (h : Fine (around U l.z) γ) (hl : l.over O) {m : ℤ} {t : ℝ}
    (ht : t ∈ (Passage.fromRay U l.z γ p θ m).I) (hO : (Passage.fromRay U l.z γ p θ m).pos t ∈ points O) :
    ∃ n : ℤ, l.marked U γ t n := by
  have ht' : t ∈ Alive (around U l.z) γ := ht
  have h1 : Complex.exp (l.log ((Passage.fromRay U l.z γ p θ m).pos t)) =
      Complex.exp (Ray.logPath (around U l.z) γ t) := by
    rw [hl.2 _ hO, h.pos_eq ht', h.walks.exp_logPath ht' (h.ne_zero ht')]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  show l.log (Ray.atPoint U l.z γ t) = deck n _
  rw [h.atPoint_eq (p := p) (θ := θ) (j := m) ht', hn]
  simp only [deck, fullTurn]
  push_cast
  ring

end Deck

/-- The start of a passage is not a fresh visit. -/
theorem seeded_ne {c : Passage} (pc : IsPath c) {z : ℂ} (hz : Seeded c z) {v : ℝ} (hv : c.fresh v) : z ≠ c.pos v := by
  intro he
  obtain ⟨d, hd, hI, -⟩ := pc.arc v hv.2.1.1
  have hr : v - d ∈ c.I := hI ⟨le_rfl, by linarith⟩
  refine hv.2.2 (Ioi (v - d)) (Ioi_mem_nhds (by linarith)) (he ▸ ?_)
  have hsub : c.I ∩ Iic (v - d) ⊆ (c.I ∩ Iic v) \ Ioi (v - d) := fun x hx =>
    ⟨⟨hx.1, le_trans hx.2 (sub_le_self v hd.le)⟩, fun h1 => absurd (mem_Ioi.1 h1) (not_lt.2 hx.2)⟩
  exact closure_mono (image_mono hsub) (hz _ hr)

section Scene

variable {k : ℝ} {𝒩 : Set Nest} {U V O : Window} {l : Sheet} {p : Seed} {θ : ℝ} {γ : Ray} {h : Fld O} {g : Fld V}
  {z : ℕ → ℂ} {φ : ℤ → ℝ} {ε : ℤ → ℕ → Ray}

/-- The helpers of the scene persist at the time `s`. -/
def Pers (k : ℝ) (U V O : Window) (l : Sheet) (p : Seed) (θ : ℝ) (γ : Ray) (z : ℕ → ℂ) (φ : ℤ → ℝ) (ε : ℤ → ℕ → Ray)
    (s : ℝ) : Prop :=
  ∀ (m : ℤ) (j : ℕ) (v : ℝ), let a := Passage.fromRay U l.z γ p θ m; let c := Passage.ray V (z j) (ε m j) k (φ m)
    l.marked U γ s m → a.pos s ∈ points O → c.fresh v → a.matchedIn c k s v → a.matchedOut c k s v

/-- **The representative near a visit.** -/
theorem exists_rep (hS : Scene 𝒩 k U V O l p θ γ h g z φ ε) {m : ℤ} {y : ℝ}
    (hy : y ∈ (Passage.fromRay U l.z γ p θ m).I) (hm : l.marked U γ y m) {O' : Set ℂ} (hO' : IsOpen O')
    (hO'O : O' ⊆ points O) (hyO : (Passage.fromRay U l.z γ p θ m).pos y ∈ O')
    (per : ∀ᶠ r in 𝓝 y, Pers k U V O l p θ γ z φ ε r) :
    Followed (Passage.fromRay U l.z γ p θ m) (fun i => Passage.ray V (z i) (ε m i) k (φ m)) k y O' := by
  have fγ := hS.fine
  set a := Passage.fromRay U l.z γ p θ m with ha
  have pa : IsPath a := fγ.isPath
  have hev : ∀ᶠ r in 𝓝 y, (a.pos r ∈ O' ∧ r ∈ a.I) ∧ Pers k U V O l p θ γ z φ ε r :=
    (((localArc_cont (pa.arc y hy)).eventually (hO'.mem_nhds hyO)).and
      ((isOpen_alive fγ.walks).mem_nhds hy)).and per
  obtain ⟨d, hd, hdN⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hyd : y ∈ ball y d := mem_ball_self hd
  have hmk : ∀ r ∈ ball y d, l.marked U γ r m := fun r hr =>
    fγ.marked_persist (p := p) (θ := θ) hS.lies (convex_ball y d).isPreconnected
      (fun w hw => (hdN w hw).1.2) (fun w hw => hO'O (hdN w hw).1.1) hyd hr hm
  refine helper_through pa (fun i => (hS.fineε m i).isPath) hO' (ball_mem_nhds y hd) ?_ hy hyO
    (fun s₀ h0 => fγ.exists_fresh hy h0) ?_ ?_
  · intro r T hf hrT W hW
    exact hS.recruit m r T hf (by rintro _ ⟨x, hx, rfl⟩; exact hO'O (hdN x (hrT hx)).1.1)
      (hmk r (hrT ⟨le_rfl, hf.1.le⟩)) W hW
  · intro i x y' σ hxy ht hσ hc hU
    exact (hS.fineε m i).stay hxy ht hσ hc (hU.trans (hO'O.trans hS.le))
  · filter_upwards [ball_mem_nhds y hd] with r hr i t hft hin
    exact (hdN r hr).2 m i t (hmk r hr) (hO'O (hdN r hr).1.1) hft hin

/-- **At a contact.** Persistence near the loop time gives persistence at the contact, for every passage `c`. -/
theorem scene_step (hstep : ContactStep) (hk : flowing k) (h𝒩 : ∀ N ∈ 𝒩, N.valid) (hN : NestLand 𝒩)
    (hS : Scene 𝒩 k U V O l p θ γ h g z φ ε) {c : Passage} (pc : IsPath c) {z₁ : ℂ} (s₁ : Seeded c z₁)
    (hp : ∀ q : ℤ × ℕ, z q.2 ≠ z₁ → PairLand 𝒩 k g (Passage.ray V (z q.2) (ε q.1 q.2) k (φ q.1)) c)
    {m : ℤ} {w u t S s y : ℝ} (hw : w < u) (hC : Contact (Passage.fromRay U l.z γ p θ m) u t S s y)
    (per : ∀ r ∈ Ioo w t, Pers k U V O l p θ γ z φ ε r) (hO : (Passage.fromRay U l.z γ p θ m).pos s ∈ points O)
    {v : ℝ} (hv : c.fresh v) (he : (Passage.fromRay U l.z γ p θ m).pos s = c.pos v)
    (hi : (Passage.fromRay U l.z γ p θ m).matchedIn c k s v) :
    (Passage.fromRay U l.z γ p θ m).matchedOut c k s v := by
  set a := Passage.fromRay U l.z γ p θ m with ha
  have hyI : y ∈ a.I := hC.loop.loop.sub (Ico_subset_Icc_self hC.old)
  have hyO : a.pos y ∈ points O := hC.eq ▸ hO
  have n₁ : z₁ ≠ a.pos s := he ▸ seeded_ne pc s₁ hv
  obtain ⟨m', hm'⟩ := exists_mark (p := p) (θ := θ) hS.fine hS.lies hyI hyO
  have hpos : (Passage.fromRay U l.z γ p θ m').pos = a.pos := pos_deck m' m
  obtain ⟨i, r, t', σ, hr, ht', hI, hT, hf, hO₁⟩ := exists_rep hS (m := m') (y := y) hyI hm'
    (O' := points O ∩ {z₁}ᶜ) (O.isOpen.inter isOpen_compl_singleton) inter_subset_left
    ⟨by rw [hpos]; exact hyO, fun h1 => n₁ (by rw [hC.eq, ← hpos]; exact (mem_singleton_iff.1 h1).symm)⟩
    (eventually_of_mem (Ioo_mem_nhds (hw.trans_le hC.old.1) hC.old.2) per)
  set c₀ := Passage.ray V (z i) (ε m' i) k (φ m') with hc₀
  have fi := hS.fineε m' i
  have hσt : σ t' ∈ c₀.I := hf.2.1 ⟨hf.1.le, le_rfl⟩
  have hz : z i ≠ z₁ := fun h1 => (hO₁ (fi.seed_mem hσt)).2 (mem_singleton_iff.2 h1)
  have hσy : σ y ∈ c₀.I := hf.2.1 (hT.maps ⟨hr.le, ht'.le⟩)
  have hpx : ∀ x ∈ Icc r t', c₀.pos (σ x) = a.pos x := fun x hx => (hT.pos x hx).trans (congrFun hpos x)
  have hpy : c₀.pos (σ y) = a.pos y := hpx y ⟨hr.le, ht'.le⟩
  exact hstep hk h𝒩 hN hS.le hS.field hS.fine.isPath fi.isPath pc (hS.self m) (hS.recurs m) (hp (m', i) hz) hC hO
    ⟨hr, ht'⟩ ⟨hI, hT.cont, hT.mono, hpx, hf⟩ (fun x hx => fi.seed_mem hx) s₁
    (by rw [hC.eq, ← hpy]; exact ne_seed fi hσy) n₁ hv he hi

/-- **All contacts in one scene**, from the step at one contact. -/
theorem persist_scene_of (hstep : ContactStep) (hk : flowing k) (h𝒩 : ∀ N ∈ 𝒩, N.valid) (hN : NestLand 𝒩)
    (hS : Scene 𝒩 k U V O l p θ γ h g z φ ε) {c : Passage} (pc : IsPath c)
    (hp : ∀ q : ℤ × ℕ, PairLand 𝒩 k g (Passage.ray V (z q.2) (ε q.1 q.2) k (φ q.1)) c)
    {z₁ : ℂ} (s₁ : Seeded c z₁) (m : ℤ) {s v : ℝ} (hs : s ∈ (Passage.fromRay U l.z γ p θ m).I)
    (hf : ¬ (Passage.fromRay U l.z γ p θ m).fresh s) (hv : c.fresh v)
    (he : (Passage.fromRay U l.z γ p θ m).pos s = c.pos v) (hO : c.pos v ∈ points O)
    (hi : (Passage.fromRay U l.z γ p θ m).matchedIn c k s v) :
    (Passage.fromRay U l.z γ p θ m).matchedOut c k s v := by
  have pa : IsPath (Passage.fromRay U l.z γ p θ m) := hS.fine.isPath
  obtain ⟨d, hd, hdI, -⟩ := pa.arc s hs
  obtain ⟨w, n, u, C, hC0, hL⟩ := hS.ladder m s hs (s + d) (hdI ⟨by linarith, le_rfl⟩) (by linarith)
  have hsT : s ∈ Ioo w (s + d) := ⟨(hL.first.trans (hL.loop 0 (Nat.zero_le n)).lt).trans hC0, by linarith⟩
  have per : ∀ r ∈ Ioo w (s + d), Pers k U V O l p θ γ z φ ε r := by
    refine ladder_induct pa hL ?_ ?_
    · intro r _ hfr m' j v' a' c' hm' hrO hv' hin
      have hfr' : a'.fresh r := fresh_deck hS.fine hfr
      have hpos : a'.pos r = c'.pos v' := by
        obtain ⟨x, hx, σ, h1, h2⟩ := (matchedIn_iff hS.fine.isPath (hS.fineε m' j).isPath hfr'.2.1.1 hv'.2.1.1).1 hin
        rw [← h1]; exact (h2.pos r ⟨hx.le, le_rfl⟩).symm
      exact hS.fresh m' j r v' ⟨hfr', hv', hpos⟩ hrO hm' hin
    · intro r _ u' t' S y hw hC per m' j v' a' c' hm' hrO hv' hin
      have hC' : Contact a' u' t' S r y := contact_deck hC
      have hrI : r ∈ a'.I := (hS.fine.isPath (p := p) (θ := θ) (j := m')).ord.out
        (hC'.loop.loop.sub ⟨hC'.loop.loop.lt.le, le_rfl⟩) hC'.loop.mem ⟨hC'.mem.1, hC'.mem.2.le⟩
      have hpos : a'.pos r = c'.pos v' := by
        obtain ⟨x, hx, σ, h1, h2⟩ := (matchedIn_iff hS.fine.isPath (hS.fineε m' j).isPath hrI hv'.2.1.1).1 hin
        rw [← h1]; exact (h2.pos r ⟨hx.le, le_rfl⟩).symm
      exact scene_step hstep hk h𝒩 hN hS (hS.fineε m' j).isPath (z₁ := z j) (fun x hx => (hS.fineε m' j).seed_mem hx)
        (fun q hq => hS.pair q (m', j) fun h1 => hq (by rw [h1])) hw hC' per hrO hv' hpos hin
  obtain ⟨i, hin, S, y, hC⟩ := exists_ladder_contact pa hL hsT hf
  exact scene_step hstep hk h𝒩 hN hS pc s₁ (fun q _ => hp q) (ladder_low hL i hin) hC
    (fun r hr => per r ⟨hr.1, hr.2.trans (hC.mem.1.trans_lt hsT.2)⟩) (he ▸ hO) hv he hi

end Scene

end IGBlueprint.Lib.N28_2P8
