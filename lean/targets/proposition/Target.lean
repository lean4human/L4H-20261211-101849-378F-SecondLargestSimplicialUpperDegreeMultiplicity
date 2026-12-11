import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [DecidableEq V] (initialVertex : V)
    (label : ℕ → Finset V → V),
    Function.Injective (Function.uncurry label) →
    (∀ s parent, label s parent ≠ initialVertex) →
    ∀ d n : ℕ, d + 2 ≤ n →
      let complex : Finset (Finset V) :=
        Nat.rec (motive := fun _ => Finset (Finset V)) {{initialVertex}}
          (fun s prev =>
            prev ∪ prev.biUnion (fun parent =>
              parent.powerset.image (fun face => insert (label (s + 1) parent) face))) n
      let faces := complex.filter (fun face => face.card = d + 1)
      let upperDegree := fun face : Finset V =>
        (complex.filter (fun coface => face ⊆ coface ∧ coface.card = face.card + 1)).card
      let degreeValues := faces.image upperDegree
      ∃ second largest : ℕ,
        second ∈ degreeValues ∧ largest ∈ degreeValues ∧ second < largest ∧
        (∀ k ∈ degreeValues, k ≤ largest) ∧
        (∀ k ∈ degreeValues, k < largest → k ≤ second) ∧
        (faces.filter (fun face => upperDegree face = second)).card =
          (d + 1) * (d + 2) / 2
