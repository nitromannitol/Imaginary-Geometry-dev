import IGBlueprint.Lib.N40_3FinPerOff
import IGBlueprint.Lib.N40_3FinPerPoo

/-!
# Node 40.3: a run at a contact does not leave its helper

`stick_contact`: let the run touch its past at the time `s`, at a place `y` where the past follows an ordinary ray (with any
angle of the list `A`). Then the run does not leave a fresh ordinary ray with which it comes into this contact. Deterministic.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N40_3Per
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N40_3Fin hiding sd Rd
open IGBlueprint.Lib.N28_1Fin (GoodPlane)
open IGBlueprint.Lib.N29_1 (ProperLine)

variable {p : Seed} {w : ℂ} {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
variable {e : PlaneRay} {s y : ℝ}

/-- A contact does not depend on the heights. -/
theorem contact_off {a : Passage} {u t S : ℝ} (h : Contact a u t S s y) (d : ℝ) :
    Contact ⟨a.I, a.pos, a.arg, d⟩ u t S s y :=
  ⟨⟨⟨h.loop.loop.lt, h.loop.loop.sub, h.loop.loop.base, h.loop.loop.inj, h.loop.loop.past, h.loop.loop.future⟩,
    h.loop.lt, h.loop.mem, h.loop.inj, h.loop.order, h.loop.off⟩, h.mem, h.old, h.eq, h.first⟩

theorem whole_off {a : Passage} (h : Whole e a) (d : ℝ) : Whole e ⟨a.I, a.pos, a.arg, d⟩ :=
  ⟨⟨h.path.ord, h.path.arc⟩, h.all, h.pos⟩

theorem sep_of {a : Passage} (ha : Whole e a) (h : GoodPlane e) (y τ : ℝ) (hy : y < τ) (he : a.pos y = a.pos τ) : Sep a y τ := by
  rw [ha.pos] at he
  obtain ⟨h1, h2⟩ := N28_2P4.loop_of_plane h hy he
  refine ⟨?_, fun s hs => ?_⟩
  · rw [ha.pos]; exact h1.mono_left (ha.earlier_sub h τ)
  · rw [ha.pos]; exact h2 s hs.le

/-- A ray of the disc has its seed in its past. -/
theorem seeded_ray {k θ : ℝ} {V : Window} {z : ℂ} {γ : Ray} (h : Fine (around V z) γ) : Seeded (Passage.ray V z γ k θ) z :=
  fun _ hr => h.seed_mem (p := .flow k 0 0) (θ := θ) (j := 0) hr

theorem seed_near {φ : ℝ} {z x : ℂ} {g : PlaneField} (h : Rd hk hG F φ z g) {v r : ℝ} (hv : ∀ q ≤ v, ln F φ z g q ∈ ball x r) :
    z ∈ closedBall x r := by
  have h1 : Tendsto (ln F φ z g) atBot (𝓝 z) := by
    have := (N22_1Fin.Starts.tendsto h.nice.full.st).add_const z
    rw [zero_add] at this
    exact this
  exact isClosed_closedBall.mem_of_tendsto h1 ((eventually_le_atBot v).mono fun q hq => ball_subset_closedBall (hv q hq))

theorem stick_contact {𝒩 : Set Nest} (h𝒩 : ∀ N ∈ 𝒩, N.valid) (hN : NestLand 𝒩) {A : ℕ → ℝ} {h : PlaneField}
    (hP : Pools hk hG 𝒩 A h) (hc : ∀ i, Charts hk hG F (A i) w h) (hgp : GoodPlane e) (hl : ProperLine e.tipLog)
    (he : ∀ t, Complex.exp (e.tipLog t) = e.η t)
    (hS : ∀ B ∈ 𝓝 (e.η s), ∀ a : Passage, Whole e a → ∃ L : Lab, L.ok ⊤ ∧ e.η s ∈ points L.win ∧
      L.sh.log (e.η s) = e.tipLog s ∧ points L.win ⊆ B ∧ SelfNear 𝒩 p.q (L.sh.field L.win p h) a s)
    (hC : ∃ u t S, Contact (ownP e 0) u t S s y)
    {b : ℕ} {c : ℂ} (hc1 : e.tipLog y + c = e.tipLog s) (hc2 : ∀ r, Complex.exp (e.tipLog r + c) = e.η r)
    (hy : Fl (U := ⊤) hk hG F (A b) w p h (fun r => e.tipLog r + c) y) (i : ℕ) :
    Stick hk hG F (A i) w h e.tipLog s := by
  intro L₀ g₀ j₀ s₁ s₁' hL₀ hg₀ hf₀ hx₀ hlog₀ hss hpast₀ hfr₀ hpos₀ hco₀
  have hex : (fun r => Complex.exp (e.tipLog r)) = e.η := funext he
  rw [he] at hx₀ hlog₀ hpos₀
  rw [hex] at hco₀ ⊢
  set a₀ := ownP e 0 with ha₀
  have hW : Whole e a₀ := whole_ownP hl he 0
  obtain ⟨L, hL, hx, hlog, -, hself⟩ := hS univ univ_mem a₀ hW
  obtain ⟨V, f, γ, hLV, -, hf, hpd, hpair⟩ := hP L hL
  -- the helper in the new disc
  obtain ⟨g, hg, hfit⟩ := hc i L hL
  obtain ⟨δ, hδ, hsub, hN₀⟩ := common_ball hL₀ hL hf₀ hfit hx₀ hx (hlog₀.trans hlog.symm)
  obtain ⟨j, v, v', hvv, hfr, hgm, hpast⟩ := move_field hg₀ hg hN₀ (i := j₀ + 1) (s := s₁) hpos₀.symm (ε := δ / 2)
    (by linarith) (by linarith)
  have hgm : Germ (ln F (A i) (rs j₀) g₀) (ln F (A i) (rs j) g) s₁ v := hgm
  have hbL : ∀ {q}, q ∈ closedBall (e.η s) (δ / 2) → q ∈ points L.win := fun hq =>
    (hsub (closedBall_subset_ball (by linarith) hq)).2
  have hz1 : rs j ∈ points L.win := hbL (seed_near (hg.rd (j + 1)) (v := v') hpast)
  have hfc : fieldCongr (sd p.q).r (restrictField L.win f) (restrictField L.win g) := by rw [hf]; exact hfit
  obtain ⟨v₁, hgm₁, hfr₁⟩ := ray_visit (hpd i j (hLV hz1)) (hg.rd (j + 1)) hLV hfc hz1
    (fun q hq => hbL (ball_subset_closedBall (hpast q (hq.trans hvv.le)))) hfr
  have hgm₁ : Germ (ln F (A i) (rs j) g) (Passage.ray V (rs j) (γ i j) p.q (A i)).pos v v₁ := hgm₁
  set c₁ := Passage.ray V (rs j) (γ i j) p.q (A i) with hc₁
  have p₁ : IsPath c₁ := (hpd i j (hLV hz1)).fine.isPath (p := .flow p.q 0 0) (θ := A i) (j := 0)
  have hG1 := hgm.trans hgm₁
  have hpv : e.η s = c₁.pos v₁ := hpos₀.trans hG1.pos.symm
  have n₁ : rs j ≠ e.η s := by
    rw [hpv]
    exact ((hpd i j (hLV hz1)).fine.ray_ne (N28_2Fin.localArc_mem hfr₁.1) p.q (A i)).symm
  -- the representative of the past
  obtain ⟨u, t, S, hC⟩ := hC
  have hys : e.η s = e.η y := by have := hC.eq; rwa [hW.pos] at this
  have hd : 0 < dist (rs j) (e.η s) := dist_pos.2 n₁
  obtain ⟨g', hg', hfit'⟩ := hc b L hL
  obtain ⟨m, x, x', hxx, hfr', hgm', hpast'⟩ := hy.chart hL hg' hfit' (by rw [hc2, ← hys]; exact hx)
    (by rw [hc2, ← hys, hlog]; exact hc1.symm) (ε := min (δ / 2) (dist (rs j) (e.η s) / 2)) (lt_min (by linarith) (by linarith))
  rw [hc2, ← hys] at hpast'
  have hgm' : Germ e.η (ln F (A b) (rs m) g') y x := by
    have h1 : (fun r => Complex.exp ((fun r => e.tipLog r + c) r)) = e.η := funext hc2
    rwa [h1] at hgm'
  have hm0 := seed_near (hg'.rd (m + 1)) (v := x') hpast'
  have hm0 : rs m ∈ closedBall (e.η s) (min (δ / 2) (dist (rs j) (e.η s) / 2)) := hm0
  have hz0 : rs m ∈ points L.win := hbL (closedBall_subset_closedBall (min_le_left _ _) hm0)
  have hne : (b, m) ≠ (i, j) := fun h1 => by
    have h2 : m = j := congrArg Prod.snd h1
    have h3 := (mem_closedBall.1 hm0).trans (min_le_right _ _)
    rw [h2] at h3; linarith
  have hfc' : fieldCongr (sd p.q).r (restrictField L.win f) (restrictField L.win g') := by rw [hf]; exact hfit'
  obtain ⟨x₁, hgm₂, hfr₂⟩ := ray_visit (hpd b m (hLV hz0)) (hg'.rd (m + 1)) hLV hfc' hz0
    (fun q hq => hbL (closedBall_subset_closedBall (min_le_left _ _) (ball_subset_closedBall (hpast' q (hq.trans hxx.le))))) hfr'
  have hgm₂ : Germ (ln F (A b) (rs m) g') (Passage.ray V (rs m) (γ b m) p.q (A b)).pos x x₁ := hgm₂
  set c₀ := Passage.ray V (rs m) (γ b m) p.q (A b) with hc₀
  have p₀ : IsPath c₀ := (hpd b m (hLV hz0)).fine.isPath (p := .flow p.q 0 0) (θ := A b) (j := 0)
  have hG2 := hgm'.trans hgm₂
  have n₀ : rs m ≠ e.η s := by
    rw [hys, ← hG2.pos]
    exact ((hpd b m (hLV hz0)).fine.ray_ne (N28_2Fin.localArc_mem hfr₂.1) p.q (A b)).symm
  -- the offset
  have hin : Co (neg a₀.pos) (neg c₁.pos) (-s) (-v₁) := by rw [hW.pos]; exact hco₀.trans hG1.co_neg
  obtain ⟨d, hd'⟩ := in_of_co (k := p.q) (hW.path.arc s (by rw [hW.all]; trivial)) hfr₁.1 hin
  set a : Passage := ⟨a₀.I, a₀.pos, a₀.arg, d⟩ with ha
  have hWa : Whole e a := whole_off hW d
  have hsa : s ∈ a.I := by rw [hWa.all]; trivial
  have hCa : Contact a u t S s y := contact_off hC d
  have hsa' : SelfNear 𝒩 p.q (L.sh.field L.win p h) a s := hself
  obtain ⟨y₀, y₁, σ, hyy, hF⟩ := follows_of_germ (a := a) p₀ hWa.all (by rw [hWa.pos]; exact hG2) hfr₂
  have hpa : a.pos = e.η := hWa.pos
  have hout := contact_near hk h𝒩 hN hLV hf hWa.path p₀ p₁ hsa' (sep_of hWa hgp) (hpair b m i j (hLV hz0) (hLV hz1) hne) hCa
    (by rw [hpa]; exact hx) hyy hF (seeded_ray (hpd b m (hLV hz0)).fine) (seeded_ray (hpd i j (hLV hz1)).fine)
    (by rw [hpa]; exact n₀) (by rw [hpa]; exact n₁) hfr₁ (by rw [hpa]; exact hpv)
    ((matchedIn_iff hWa.path p₁ hsa (N28_2Fin.localArc_mem hfr₁.1)).2 hd')
  obtain ⟨u', hu', σ', h0, hσ'⟩ := (matchedOut_iff hWa.path p₁ hsa (N28_2Fin.localArc_mem hfr₁.1)).1 hout
  have h5 : Co e.η c₁.pos s v₁ := ⟨u', hu', σ', h0, hσ'.cont, hσ'.mono, fun r hr => by rw [hσ'.pos r hr, hpa]⟩
  exact h5.trans hG1.co.symm

end IGBlueprint.Lib.N40_3Per
