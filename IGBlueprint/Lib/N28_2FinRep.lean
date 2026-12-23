import IGBlueprint.Lib.N28_2FinHyp

/-!
# Node 28.2: ordinary representatives of a conical ray in a small window, almost surely

`rep_det`: the deterministic part. `Cast`: the joint situation (a conical ray, and an ordinary family
over the zero-boundary field of a proper window `V`, whose law is only dominated, with one common
field in `O`). `Cast.rep`: almost surely every live visit in `O` on the given sheet is followed by one
helper of the family, from the frozen 27.5, `Persistence` and `ConicalHelpers`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint N25_6Fin

/-- One helper of the list follows the receiver through the visit `s`, inside `O'`. -/
def Followed (a : Passage) (c : ℕ → Passage) (k s : ℝ) (O' : Set ℂ) : Prop :=
  ∃ i, ∃ r t, ∃ τ : ℝ → ℝ, r < s ∧ s < t ∧ Icc r t ⊆ a.I ∧ Track a (c i) k r t τ ∧
    (c i).freshInterval (τ r) (τ t) ∧ (c i).earlier (τ t) ⊆ O'

theorem rep_det {U V O : Window} {l : Sheet} {γ : Ray} {δ : ℕ → Ray} {z : ℕ → ℂ} {p : Seed}
    {θ φ k : ℝ} {m : ℤ} (fγ : Fine (around U l.z) γ) (fδ : ∀ i, Fine (around V (z i)) (δ i))
    (hl : l.over O) (hOV : O ≤ V)
    (rec : ∀ r T, (Passage.fromRay U l.z γ p θ m).freshInterval r T →
      (Passage.fromRay U l.z γ p θ m).pos '' Icc r T ⊆ points O → l.marked U γ r m →
      ∀ N ∈ 𝓝 ((Passage.fromRay U l.z γ p θ m).pos r), ∃ i, ∃ s ∈ Ioo r T,
        ∃ t ∈ (Passage.ray V (z i) (δ i) k φ).I, (Passage.ray V (z i) (δ i) k φ).fresh t ∧
          (Passage.ray V (z i) (δ i) k φ).earlier t ⊆ N ∧
          (Passage.ray V (z i) (δ i) k φ).earlier t ∩
            (Passage.fromRay U l.z γ p θ m).pos '' Icc r T ⊆
              {(Passage.fromRay U l.z γ p θ m).pos s} ∧
          (Passage.fromRay U l.z γ p θ m).matchedOut (Passage.ray V (z i) (δ i) k φ) k s t)
    (per : ∀ i s t, s ∈ (Passage.fromRay U l.z γ p θ m).I →
      (Passage.fromRay U l.z γ p θ m).pos s = (Passage.ray V (z i) (δ i) k φ).pos t →
      (Passage.fromRay U l.z γ p θ m).pos s ∈ points O → l.marked U γ s m →
      (Passage.ray V (z i) (δ i) k φ).fresh t →
      (Passage.fromRay U l.z γ p θ m).matchedIn (Passage.ray V (z i) (δ i) k φ) k s t →
      (Passage.fromRay U l.z γ p θ m).matchedOut (Passage.ray V (z i) (δ i) k φ) k s t)
    {s : ℝ} (hs : s ∈ Alive (around U l.z) γ) (hm : l.marked U γ s m) {O' : Set ℂ} (hO' : IsOpen O')
    (hO'O : O' ⊆ points O) (hsO : (Passage.fromRay U l.z γ p θ m).pos s ∈ O') :
    Followed (Passage.fromRay U l.z γ p θ m) (fun i => Passage.ray V (z i) (δ i) k φ) k s O' := by
  set a := Passage.fromRay U l.z γ p θ m with ha
  have pa : IsPath a := fγ.isPath
  have pc : ∀ i, IsPath (Passage.ray V (z i) (δ i) k φ) := fun i => (fδ i).isPath
  have hsI : s ∈ a.I := hs
  have hev : ∀ᶠ y in 𝓝 s, a.pos y ∈ O' ∧ y ∈ a.I :=
    ((localArc_cont (pa.arc s hsI)).eventually (hO'.mem_nhds hsO)).and
      ((isOpen_alive fγ.walks).mem_nhds hs)
  obtain ⟨d, hd, hdN⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hsd : s ∈ Metric.ball s d := Metric.mem_ball_self hd
  have hmk : ∀ y ∈ Metric.ball s d, l.marked U γ y m := fun y hy =>
    fγ.marked_persist (p := p) (θ := θ) hl (convex_ball s d).isPreconnected
      (fun w hw => (hdN w hw).2) (fun w hw => hO'O (hdN w hw).1) hsd hy hm
  refine helper_through pa pc hO' (Metric.ball_mem_nhds s hd) ?_ hsI hsO
    (fun s₀ h0 => fγ.exists_fresh hs h0) ?_ ?_
  · intro r T hf hrT W hW
    have hr : r ∈ Icc r T := ⟨le_rfl, hf.1.le⟩
    exact rec r T hf (by rintro _ ⟨y, hy, rfl⟩; exact hO'O (hdN y (hrT hy)).1) (hmk r (hrT hr)) W hW
  · intro i x y σ hxy ht hσ hc hU
    exact (fδ i).stay hxy ht hσ hc (hU.trans (hO'O.trans hOV))
  · filter_upwards [Metric.ball_mem_nhds s hd] with y hy i t hft hin
    have hyI := (hdN y hy).2
    have htI : t ∈ (Passage.ray V (z i) (δ i) k φ).I := hft.2.1.1
    have hpos : a.pos y = (Passage.ray V (z i) (δ i) k φ).pos t := by
      obtain ⟨u, hu, σ, h1, h2⟩ := (matchedIn_iff pa (pc i) hyI htI).1 hin
      rw [← h1, h2.pos y ⟨hu.le, le_rfl⟩]
    exact per i y t hyI hpos (hO'O (hdN y hy).1) (hmk y hy) hft hin

end IGBlueprint.Lib.N28_2Fin
