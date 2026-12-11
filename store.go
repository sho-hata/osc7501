package osc7501

import (
	"maps"
	"slices"
)

// Record is the current state of one id, as a terminal displays it.
// App is resolved through the nearest ancestor when the record has none.
type Record struct {
	ID       ID
	State    State
	Kind     Kind
	Progress Progress
	App      string
	Title    string
	Msg      string
}

type entry struct {
	report  Report
	updated uint64
}

// Store holds the records of one terminal. It trusts that reports come
// from [Parse]. A Store is not safe for concurrent use.
type Store struct {
	limit   int
	clock   uint64
	records map[ID]entry
}

// NewStore returns a Store that keeps at most limit records. A limit of 0
// means [DefaultRecords]; anything below [MinRecords] is raised to it.
func NewStore(limit int) *Store {
	if limit == 0 {
		limit = DefaultRecords
	}
	return &Store{limit: max(limit, MinRecords), records: map[ID]entry{}}
}

// Apply applies one report. [Clear] removes the addressed record and every
// record beneath it, or every record when the report has no id. Any other
// report replaces its record completely. A report that would create a record
// past the limit first evicts the record updated least recently.
func (s *Store) Apply(r Report) {
	if r.State == Clear {
		maps.DeleteFunc(s.records, func(id ID, _ entry) bool { return r.ID.Contains(id) })
		return
	}
	if _, ok := s.records[r.ID]; !ok && len(s.records) >= s.limit {
		s.evictOldest()
	}
	s.clock++
	s.records[r.ID] = entry{report: r, updated: s.clock}
}

// EndActive removes working and blocked records. Call it when the attached
// process exits and when a new shell prompt starts (OSC 133 ; A). Done and
// error records survive both.
func (s *Store) EndActive() {
	maps.DeleteFunc(s.records, func(_ ID, e entry) bool { return e.report.State.takesProgress() })
}

// Reset removes every record. Call it on a full reset (RIS), not on a soft
// reset (DECSTR).
func (s *Store) Reset() { clear(s.records) }

// Get returns the record for id.
func (s *Store) Get(id ID) (Record, bool) {
	e, ok := s.records[id]
	if !ok {
		return Record{}, false
	}
	return s.record(e.report), true
}

// Records returns every record, sorted by id with Root first.
func (s *Store) Records() []Record {
	out := make([]Record, 0, len(s.records))
	for _, id := range slices.Sorted(maps.Keys(s.records)) {
		out = append(out, s.record(s.records[id].report))
	}
	return out
}

func (s *Store) record(r Report) Record {
	app := r.App
	for id, ok := r.ID.Parent(); app == "" && ok; id, ok = id.Parent() {
		app = s.records[id].report.App
	}
	return Record{
		ID: r.ID, State: r.State, Kind: r.Kind, Progress: r.Progress,
		App: app, Title: r.Title, Msg: r.Msg,
	}
}

func (s *Store) evictOldest() {
	var oldest ID
	first := true
	for id, e := range s.records {
		if first || e.updated < s.records[oldest].updated {
			oldest, first = id, false
		}
	}
	delete(s.records, oldest)
}
