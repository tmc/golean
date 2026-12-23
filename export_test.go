package lean

import "github.com/tmc/golean/liblean"

// LayoutFacts returns the lean.h layout values the object layer assumes,
// keyed as testdata/layout.c prints them.
func LayoutFacts() map[string]uint64 {
	facts := map[string]uint64{
		"header":       headerSize,
		"tag":          offsetTag,
		"other":        offsetOther,
		"ctor_objs":    headerSize,
		"str_size":     offsetStrSize,
		"str_length":   offsetStrLength,
		"str_data":     offsetStrData,
		"sticky":       rcSticky,
		"max_ctor_tag": MaxCtorTag,
		"string_tag":   TagString,
	}
	if liblean.LegacyCounter {
		delete(facts, "sticky")
		facts["no_sticky"] = 1
	}
	return facts
}

var CheckVersion = checkVersion
